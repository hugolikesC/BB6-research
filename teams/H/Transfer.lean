import Literal
import Champion
import Antihydra

/- Prove that the two supplied encodings follow the literal coordinate model.
   This file uses the supplied results. The experiments use no Lean oracle. -/
namespace Audit
set_option autoImplicit false
set_option maxRecDepth 4096
open Q Move

def pad : List Bool → Side
  | [] => nil
  | x::xs => push x (pad xs)

def cq : Champion.State → Q
  | .A => A | .B => B | .C => C | .D => D | .E => E | .F => F | .Z => Z

def cv (c : Champion.Conf) : View :=
  match c.dir with
  | .L => left (cq c.state) (pad c.left) (pad c.right)
  | .R => right (cq c.state) (pad c.left) (pad c.right)

theorem cv_state (c : Champion.Conf) : (cv c).q = Z ↔ c.state = .Z := by
  rcases c with ⟨l,d,q,r⟩
  cases d <;> cases q <;> simp [cv, left, right, cq]

theorem cv_step (c : Champion.Conf) :
    (Champion.step c).map cv =
    if c.state = .Z then none else some (tick champ (cv c)) := by
  rcases c with ⟨l,d,q,r⟩
  cases d
  · cases q <;> cases l with
    | nil => rfl
    | cons b l => cases b <;> rfl
  · cases q <;> cases r with
    | nil => rfl
    | cons b r => cases b <;> rfl

theorem cv_run {n : Nat} {c d : Champion.Conf} (h : Champion.Goes c n d) :
    replay champ n (cv c) = cv d ∧
    ∀ j, j < n → (replay champ j (cv c)).q ≠ Z := by
  unfold Champion.Goes at h
  induction n generalizing c with
  | zero =>
    rw [Champion.run, Option.some.injEq] at h
    subst d
    exact ⟨rfl,fun j hj => by omega⟩
  | succ n ih =>
    rw [Champion.run] at h
    have s := cv_step c
    cases e : Champion.step c with
    | none => simp [e] at h
    | some u =>
      rw [e] at h s
      have live : c.state ≠ .Z := by intro hz; simp [hz] at s
      rw [if_neg live] at s
      have s := Option.some.inj s
      change cv u = tick champ (cv c) at s
      obtain ⟨v,p⟩ := ih (c := u) h
      constructor
      · rw [replay, ←s, v]
      · intro j hj
        cases j with
        | zero => exact mt (cv_state c).mp live
        | succ j => rw [replay, ←s]; exact p _ (by omega)

theorem pad_count (w : List Bool) (r : Nat) (h : w.length ≤ r) :
    count (pad w) r = Champion.pop w := by
  induction w generalizing r with
  | nil => exact count_nil _
  | cons b w ih =>
    cases r with
    | zero => simp at h
    | succ r =>
      change b.toNat + count (pad w) r = _
      rw [ih r (by simpa using h)]
      cases b <;> simp [Champion.pop, Nat.add_comm]

theorem cv_score (s : Raw) (c : Champion.Conf) (h : view s = cv c) :
    Score s (Champion.score c) := by
  rcases c with ⟨l,d,q,r⟩
  refine ⟨l.length + r.length, ?_⟩
  intro n hn
  have a := pad_count l n (by omega)
  have b := pad_count r n (by omega)
  have e := pad_count l (n+1) (by omega)
  have f := pad_count r (n+1) (by omega)
  rw [count] at e f
  rw [h]
  cases d <;> simp only [population, cv, left, right, Champion.score] <;> omega

theorem cv_summary (n score : Nat) (d : Champion.Conf) (h : Champion.Goes Champion.blank n d)
    (z : d.state = .Z) (sc : Champion.score d = score) :
    First champ n ∧ Score (run champ n blank) score ∧ view (run champ n blank) = cv d := by
  obtain ⟨v,p⟩ := cv_run h
  have t : view (run champ n blank) = cv d := (observe_run champ _ blank).trans v
  refine ⟨⟨?_,?_⟩,sc ▸ cv_score _ _ t,t⟩
  · exact (congrArg View.q t).trans ((cv_state _).mpr z)
  · intro j hj
    change (view (run champ j blank)).q ≠ Z
    rw [observe_run]
    exact p j hj

open scoped Champion in
theorem champion_raw :
    First champ runtime6 ∧ Score (run champ runtime6 blank) ones6 ∧
    view (run champ runtime6 blank) = cv Champion.finalTape :=
  cv_summary _ _ _ Champion.fullRun Champion.exactResult.2.1 Champion.exactResult.2.2.1

def aq : Antihydra.Q → Q
  | .A => A | .B => B | .C => C | .D => D | .E => E | .F => F | .Z => Z

def av : Antihydra.Cfg → View
  | .L q l r => left (aq q) l r
  | .R q l r => right (aq q) l r

theorem av_state (c : Antihydra.Cfg) : (av c).q = Z ↔ Antihydra.state c = .Z := by
  cases c with
  | L q l r | R q l r => cases q <;> simp [av, aq, left, right, Antihydra.state]

theorem split_side (l : Side) : l = push (l 0) (tail l) := by
  funext n
  cases n <;> rfl

theorem av_step (c : Antihydra.Cfg) :
    av (Antihydra.step c) = tick (hydra true R) (av c) := by
  cases c with
  | L q l r =>
    rw [split_side l]
    cases q <;> cases (l 0) <;> rfl
  | R q l r =>
    rw [split_side r]
    cases q <;> cases (r 0) <;> rfl

theorem av_run (n : Nat) (c : Antihydra.Cfg) :
    replay (hydra true R) n (av c) = av (Antihydra.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [replay, ←av_step, ih, Antihydra.run]

theorem av_raw (n : Nat) :
    view (run (hydra true R) n blank) = av (Antihydra.run n Antihydra.blank) :=
  (observe_run _ _ _).trans (av_run n Antihydra.blank)

/-- Changing only the write and move of F0 preserves the full snapshot
    until halt, and preserves the control state at all times. -/
theorem same_state (w : Bool) (d : Move) (t : Nat) :
    let a := run (hydra true R) t blank
    let b := run (hydra w d) t blank
    b.q = a.q ∧ (a.q ≠ Z → b = a) := by
  induction t with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ t ih =>
    rw [run_add, run_add]
    obtain ⟨eq,live⟩ := ih
    generalize run (hydra true R) t blank = a at *
    generalize run (hydra w d) t blank = b at *
    by_cases hz : a.q = Z
    · rw [stuck _ hz, stuck _ (eq.trans hz)]
      exact ⟨eq,fun h => False.elim (h hz)⟩
    · rw [live hz]
      rcases a with ⟨q,p,cells⟩
      cases q <;> cases hc : cells p <;>
        simp [run, step, hydra, hc]

theorem hydra_z (w : Bool) (d : Move) (n : Nat) :
    (run (hydra w d) n blank).q = Z ↔
    Antihydra.state (Antihydra.run n Antihydra.blank) = .Z := by
  rw [(same_state w d n).1]
  change (view (run (hydra true R) n blank)).q = Z ↔ _
  rw [av_raw, av_state]

theorem hydra_raw (w : Bool) (d : Move) :
    Halts (hydra w d) ↔ ∃ n, Antihydra.credit n < 0 := by
  rw [←Antihydra.halt_iff]
  exact exists_congr (hydra_z w d)

theorem hydra_raw_time (w : Bool) (d : Move) (n : Nat)
    (h : Antihydra.safe n) (f : Antihydra.credit (n+1) < 0) :
    First (hydra w d) (Antihydra.clock (n+1)) := by
  obtain ⟨e,b⟩ := Antihydra.first_failure n h f
  exact ⟨(hydra_z ..).mpr e, fun u hu hz => b u hu ((hydra_z ..).mp hz)⟩

#print axioms champion_raw
#print axioms hydra_raw
#print axioms hydra_raw_time
end Audit
