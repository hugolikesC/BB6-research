import Raw295

/-! A local equivalence, with a step and final tape comparison.
The two IDs already appear in BusyCoq, Eqv_v3.TM226.
Standard table = 1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA1RZ.
Second table   = 1RB0RA_0RC0LB_1LD0RF_1LE1RA_1RD1RB_0RA1RZ.
-/
namespace Bell295
open State Dir
set_option autoImplicit false

def twinTable : State → Bool → Option (Bool × Dir × State)
 | C,true => some (false,R,F)
 | F,false => some (false,R,A)
 | q,b => table q b

def twin (c : Conf) : Option Conf :=
  match twinTable c.q c.here with
  | none => none
  | some (w,L,q) => some ⟨q,c.left 0,drop1 c.left,push w c.right⟩
  | some (w,R,q) => some ⟨q,c.right 0,push w c.left,drop1 c.right⟩

def Active (c : Conf) := c.q ≠ F ∧ c.q ≠ Z

def after (b : Bool) (l r : Bits) : Conf :=
  ⟨Z,r 0,push true (push b l),drop1 r⟩

inductive Block (c : Conf) : Prop where
| ordinary (e : Conf) (live : Active e)
    (h : tm c = some e) (h' : twin c = some e)
| pair (e : Conf) (live : Active e)
    (h : ReachesIn tm 4 c e) (h' : ReachesIn twin 2 c e)
| last (l r : Bits)
    (h : ReachesIn tm 2 c (after true l r)) (h' : ReachesIn twin 2 c (after false l r))

theorem blocks (c : Conf) (start : Active c) : Block c := by
  rcases c with ⟨q,b,l,r⟩
  cases q <;> cases b <;> first
    | exact False.elim (start.1 rfl)
    | exact False.elim (start.2 rfl)
    | refine Block.ordinary _ ?_ rfl rfl
      simp [Active]
    | cases h : r 0
      · apply Block.pair ⟨A,r 1,push false (push false l),drop1 (drop1 r)⟩
        · simp [Active]
        · simp [ReachesIn, run, tm, table, h, push, drop1]
          exact ⟨rfl,rfl⟩
        · simp [ReachesIn, run, twin, twinTable, h, push, drop1]
      · apply Block.last l (drop1 r)
        · simp [ReachesIn, run, tm, table, h, after, drop1]
        · simp [ReachesIn, run, twin, twinTable, table, h, after, drop1]

def StopsAt (f : Conf → Option Conf) (c : Conf) (n : Nat) :=
  ∃ d, ReachesIn f n c d ∧ d.q = Z

def Joint (c : Conf) :=
  ∃ (m k : Nat) (l r : Bits), ReachesIn tm (m+2*k) c (after true l r) ∧
    ReachesIn twin m c (after false l r) ∧ 2*k+2 ≤ m

theorem peel {f : Conf → Option Conf} (done : ∀ d : Conf, d.q = Z → f d = none)
    {c e : Conf} {n m : Nat} (h : StopsAt f c n) (a : ReachesIn f m c e) :
    m ≤ n ∧ StopsAt f e (n-m) := by
  obtain ⟨d,path,hz⟩ := h
  unfold ReachesIn at *
  have le : m ≤ n := by
    apply Nat.le_of_not_lt
    intro x
    have de : m = n + (m-n-1+1) := by omega
    rw [de, run_add, path] at a
    change run f (m-n-1+1) d = some e at a
    rw [run, done d hz] at a
    contradiction
  refine ⟨le, d, ?_, hz⟩
  have hh : run f (m + (n-m)) c = some d := by rwa [Nat.add_sub_of_le le]
  rw [run_add, a] at hh
  exact hh

theorem prepend {c e : Conf} {m s : Nat} (h : ReachesIn tm (m+2*s) c e)
    (h' : ReachesIn twin m c e) (le : 2*s ≤ m) (hj : Joint e) : Joint c := by
  obtain ⟨u,k,l,r,h1,h2,b⟩ := hj
  refine ⟨m+u,s+k,l,r,?_,h'.trans h2,by omega⟩
  rw [show m + u + 2 * (s+k) = (m+2*s) + (u+2*k) by omega]
  exact h.trans h1

theorem stop_tm (d : Conf) (h : d.q = Z) : tm d = none := by simp [tm,h,table]
theorem stop_twin (d : Conf) (h : d.q = Z) : twin d = none := by simp [twin,h,twinTable,table]

theorem coupled (n : Nat) (c : Conf) (live : Active c)
    (h : StopsAt tm c n ∨ StopsAt twin c n) : Joint c := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    cases blocks c live with
    | ordinary e good a b =>
      have p : ReachesIn tm 1 c e := by simp [ReachesIn,run,a]
      have q : ReachesIn twin 1 c e := by simp [ReachesIn,run,b]
      apply prepend (m:=1) (s:=0) p q (by decide)
      rcases h with h|h
      · obtain ⟨le,tail⟩ := peel stop_tm h p
        exact ih (n-1) (by omega) e good (.inl tail)
      · obtain ⟨le,tail⟩ := peel stop_twin h q
        exact ih (n-1) (by omega) e good (.inr tail)
    | pair e good p q =>
      apply prepend (m:=2) (s:=1) p q (by decide)
      rcases h with h|h
      · obtain ⟨le,tail⟩ := peel stop_tm h p
        exact ih (n-4) (by omega) e good (.inl tail)
      · obtain ⟨le,tail⟩ := peel stop_twin h q
        exact ih (n-2) (by omega) e good (.inr tail)
    | last l r p q => exact ⟨2,0,l,r,p,q,by decide⟩

theorem twin_iff : (∃ n, StopsAt tm blank n) ↔ (∃ n, StopsAt twin blank n) := by
  have live : Active blank := by simp [Active,blank]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨m,k,l,r,_,b,_⟩ := coupled n blank live (.inl h)
    exact ⟨m,_,b,rfl⟩
  · rintro ⟨n,h⟩
    obtain ⟨m,k,l,r,b,_,_⟩ := coupled n blank live (.inr h)
    exact ⟨m+2*k,_,b,rfl⟩

#print axioms coupled
#print axioms twin_iff
end Bell295
