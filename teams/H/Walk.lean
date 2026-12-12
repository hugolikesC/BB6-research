import Literal

/- Timed, translated segments. These use only the independent interpreter. -/
namespace Audit
set_option autoImplicit false
open Q Move
def dist (m : Table) : Nat → View → Int
  | 0, _ => 0
  | n+1, v => shift m v + dist m n (tick m v)

def Walk (m : Table) (a : View) (n : Nat) (d : Int) (b : View) : Prop :=
  (replay m n a, dist m n a) = (b,d)

theorem split_run (m : Table) (a : View) (i j : Nat) :
    replay m (i+j) a = replay m j (replay m i a) ∧
    dist m (i+j) a = dist m i a + dist m j (replay m i a) := by
  induction i generalizing a with
  | zero => simp [replay, dist]
  | succ i ih =>
    obtain ⟨v,d⟩ := ih (tick m a)
    rw [Nat.succ_add, replay, dist, v, d, replay, dist, Int.add_assoc]
    exact ⟨rfl,rfl⟩

theorem pos_run (m : Table) (n : Nat) (s : Raw) :
    (run m n s).p = s.p + dist m n (view s) := by
  induction n generalizing s with
  | zero => simp [dist,run]
  | succ n ih => rw [run, ih, motion, observation, dist, Int.add_assoc]

variable {m : Table} {a b c : View} {i j : Nat} {d e : Int}

theorem Walk.join (f : Walk m a i d b) (g : Walk m b j e c) :
    Walk m a (i+j) (d+e) c := by
  obtain ⟨v1,t1⟩ := Prod.mk.inj f
  obtain ⟨v2,t2⟩ := Prod.mk.inj g
  obtain ⟨v,t⟩ := split_run m a i j
  unfold Walk
  rw [v, t, v1, v2, t1, t2]

theorem Walk.as (f : Walk m a i d b) (time : i = j) (disp : d = e) :
    Walk m a j e b := time ▸ disp ▸ f

theorem Walk.apply (f : Walk m a i d b) {s : Raw} (v : view s = a) :
    view (run m i s) = b ∧ (run m i s).p = s.p + d := by
  rw [observe_run, pos_run, v]
  exact ⟨(Prod.mk.inj f).1, congrArg (s.p + ·) (Prod.mk.inj f).2⟩

def ones : Nat → Side → Side
  | 0, l => l
  | n+1, l => push true (ones n l)

theorem ones_add (i j : Nat) (l : Side) : ones (i+j) l = ones i (ones j l) := by
  induction i with
  | zero => simp [ones]
  | succ i ih => rw [Nat.succ_add, ones, ih, ones]

theorem ones_tail (i : Nat) (l : Side) : ones i (push true l) = push true (ones i l) :=
  (ones_add i 1 l).symm

theorem count_ones (i r : Nat) (h : i ≤ r) :
    count (ones i nil) r = i := by
  induction i generalizing r with
  | zero => exact count_nil _
  | succ i ih =>
    cases r with
    | zero => omega
    | succ r =>
      change 1 + count (ones i nil) r = _
      rw [ih r (by omega)]
      omega

theorem push_zero : push false nil = nil := by
  funext n
  cases n <;> rfl

end Audit
