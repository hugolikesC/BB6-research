import Machine

namespace Ternary
open Cfg

abbrev Pair := Nat × Nat

-- The sentinel version of T. A hit on either forbidden diagonal is followed
-- by (0, _) or (_, 1). All ordinary starts use m ≥ 1, n ≥ 2.
def arStep : Option Pair → Option Pair
  | none => none
  | some (m,n) =>
      if m = 0 ∨ n ≤ 1 then none
      else if n ≤ m then some (m - n, 3 * n)
      else some (3 * m + 1, n - m)

def arRun : Nat → Option Pair → Option Pair
  | 0,s => s
  | k+1,s => arRun k (arStep s)

def Hit (x : Pair) := ∃ n, arRun n (some x) = none

theorem ar_add (s : Option Pair) (i j : Nat) :
    arRun (i+j) s = arRun j (arRun i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add]; exact ih _

theorem ar_none (n : Nat) : arRun n none = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem live_ne {s : Cfg} (h : s ≠ halt) (M : Machine) {x : Cfg}
    {k t : Nat} (a : run M k x = s) (b : run M t x = halt) :
    k < t ∧ run M (t-k) s = halt := by
  have w : k < t := by
    apply Classical.byContradiction; intro h'
    have eq : k = t + (k-t) := by omega
    rw [eq, run_add, b, run_halt] at a
    exact h a.symm
  refine ⟨w, ?_⟩
  rw [← a, ← run_add, Nat.add_sub_of_le (by omega : k ≤ t), b]

theorem live_ar {s : Pair} {x : Option Pair}
    {k t : Nat} (a : arRun k x = some s) (b : arRun t x = none) :
    k < t ∧ arRun (t-k) (some s) = none := by
  have w : k < t := by
    apply Classical.byContradiction; intro h'
    have eq : k = t + (k-t) := by omega
    rw [eq, ar_add, b, ar_none] at a
    contradiction
  refine ⟨w, ?_⟩
  rw [← a, ← ar_add, Nat.add_sub_of_le (by omega : k ≤ t), b]

-- Synchronous sampling, permitting one or two arithmetic updates per sample.
def Advance (M : Machine) (cfg : X → Cfg) (xy : X → Pair) (x : X) : Prop :=
  (Halts M (cfg x) ∧ Hit (xy x)) ∨
  ∃ (y : X) (i j : Nat), 0 < i ∧ 0 < j ∧ j ≤ 2 ∧
    R M (cfg x) i (cfg y) ∧ arRun j (some (xy x)) = some (xy y)

theorem equiv (M : Machine) (cfg : X → Cfg) (xy : X → Pair)
    (valid : ∀ x, cfg x ≠ halt) (advance : ∀ x, Advance M cfg xy x) (x : X) :
    Halts M (cfg x) ↔ Hit (xy x) := by
  constructor
  · rintro ⟨t, h⟩
    induction t using Nat.strongRecOn generalizing x with
    | ind t ih =>
      rcases advance x with h'|⟨y,i,j,hi,hj,_,hr,ha⟩
      · exact h'.2
      have ⟨ht, hy⟩ := live_ne (valid y) M hr h
      have ⟨n,hn⟩ := ih (t-i) (by omega) y hy
      exact ⟨j+n, by rw [ar_add, ha, hn]⟩
  · rintro ⟨t, h⟩
    induction t using Nat.strongRecOn generalizing x with
    | ind t ih =>
      rcases advance x with h'|⟨y,i,j,hi,hj,_,hr,ha⟩
      · exact h'.1
      have ⟨ht,hy⟩ := live_ar ha h
      exact hr.halts.mpr (ih (t-j) (by omega) y hy)

-- Guarded formulation, with the two forbidden diagonals as terminal events.
inductive ReachesDiagonal : Nat → Nat → Prop
 | stop {m n} (h : n = m ∨ n = m+1) : ReachesDiagonal m n
 | left {m n} (h : m > n) (t : ReachesDiagonal (m-n) (3*n)) : ReachesDiagonal m n
 | right {m n} (h : n > m+1) (t : ReachesDiagonal (3*m+1) (n-m)) : ReachesDiagonal m n

theorem hit_iff_diagonal (m n : Nat) (hm : m ≥ 1) (hn : n ≥ 2) :
    Hit (m,n) ↔ ReachesDiagonal m n := by
  constructor
  · rintro ⟨t, ht⟩
    induction t generalizing m n with
    | zero => contradiction
    | succ t ih =>
      rw [arRun, arStep, if_neg (by omega : ¬ (m = 0 ∨ n ≤ 1))] at ht
      by_cases h : n = m ∨ n = m + 1
      · exact .stop h
      split at ht
      · exact .left (by omega) (ih _ _ (by omega) (by omega) ht)
      · exact .right (by omega) (ih _ _ (by omega) (by omega) ht)
  · intro h
    induction h with
    | @stop m n h =>
      refine ⟨2, ?_⟩
      rw [arRun, arStep, if_neg (by omega : ¬(m = 0 ∨ n ≤ 1))]
      split <;> rw [arRun, arStep, if_pos (by omega)] <;> rfl
    | @left m n h _ ih =>
      have ⟨t, ht⟩ := ih (by omega) (by omega)
      exact ⟨t+1, by rw [arRun, arStep, if_neg (by omega), if_pos (by omega), ht]⟩
    | @right m n h _ ih =>
      have ⟨t, ht⟩ := ih (by omega) (by omega)
      exact ⟨t+1, by rw [arRun, arStep, if_neg (by omega), if_neg (by omega), ht]⟩

end Ternary
