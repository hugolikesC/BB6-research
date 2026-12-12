import Sweeps
import Pair

namespace Ternary
open Cfg Q

-- Any positive number of raw transitions.
def More (M : Machine) (x y : Cfg) := ∃ i, 0 < i ∧ R M x i y
theorem R.more {M : Machine} {x y : Cfg} {i : Nat} (r : R M x i y)
    (h : 0 < i) : More M x y := ⟨i,h,r⟩
theorem More.trans {M : Machine} {x y z : Cfg} (u : More M x y) (v : More M y z) :
    More M x z := by
  have ⟨i, hi, ri⟩ := u
  have ⟨j, hj, rj⟩ := v
  exact ⟨i+j, by omega, ri.trans rj⟩
theorem More.extend {M : Machine} {x y z : Cfg} (u : More M x y)
    (v : ∃ j, R M y j z) : More M x z := by
  have ⟨i, hi, ri⟩ := u
  have ⟨j, rj⟩ := v
  exact ⟨i+j, by omega, ri.trans rj⟩

theorem Advance.move {M : Machine} {cfg : X → Cfg} {xy : X → Pair}
    {x : X} (y : X) (j : Nat) (r : More M (cfg x) (cfg y))
    (a : arRun j (some (xy x)) = some (xy y))
    (h : 0 < j ∧ j ≤ 2) : Advance M cfg xy x := by
  have ⟨i,hi,ri⟩ := r
  exact Or.inr ⟨y,i,j,hi,h.1,h.2,ri,a⟩

abbrev Label := Bool × Nat × Nat

namespace Line446

def family (p : Bool) (a b c : Nat) : Cfg :=
  go (ones (2*a+2+p.toNat) nilT) E (ones (2*b+2) (t0 (ones (2*c+2) nilT)))
def cfg (x : Label) := family x.1 x.2.1 0 x.2.2
def xy : Label → Pair
 | (false,a,c) => (c,a+5)
 | (true,a,c) => (a+5,c+1)

theorem peel (p : Bool) (a b c : Nat) :
    More m446 (family p a (b+1) (c+1)) (family p (a+3) b c) := by
  cases p
  · exact (even11 a b c).more (by omega)
  · exact (odd11 a b c).more (by omega)

theorem diagonal (p : Bool) (a b c d : Nat) :
    ∃ t, R m446 (family p a (b+d) (c+d)) t (family p (a+3*d) b c) := by
  induction d generalizing a with
  | zero => exact ⟨0,rfl⟩
  | succ d ih =>
    have ⟨i,_,ri⟩ := peel p a (b+d) (c+d)
    have ⟨j,rj⟩ := ih (a+3)
    rw [show a+3*(d+1) = a+3+3*d by omega]
    exact ⟨i+j,ri.trans rj⟩

theorem finish (p : Bool) (a : Nat) : Advance m446 cfg xy (p,a,0) := by
  cases p
  · exact Or.inl ⟨⟨7, even00 a⟩,⟨1,rfl⟩⟩
  · exact Or.inl ⟨⟨7, odd00 a⟩,⟨1,rfl⟩⟩

theorem single (p : Bool) (a : Nat) : Advance m446 cfg xy (p,a,1) := by
  cases p with
  | true =>
    apply Advance.move (false,1,a+3) 1
    · exact (odd01 a).more (by omega)
    · simp only [arRun, arStep, xy, Option.some.injEq, Prod.mk.injEq]
      split <;> try omega
      split <;> simp <;> omega
    · omega
  | false =>
    cases a with
    | zero =>
      apply Advance.move (false,7,0) 2
      · have r : More m446 (family false 0 0 1) (family true 2 2 1) :=
          (even01 0).more (by omega)
        have s : More m446 (family true 5 1 0) (family false 7 0 0) :=
          (odd10 5 0).more (by omega)
        exact (r.trans (peel true 2 1 0)).trans s
      · rfl
      · omega
    | succ a =>
      apply Advance.move (true,8,a) 2
      · have r : More m446 (family false (a+1) 0 1) (family true 2 2 (a+2)) :=
          (even01 (a+1)).more (by omega)
        exact r.extend (diagonal true 2 0 a 2)
      · rw [xy, xy, arRun, arStep, if_neg (by omega), if_neg (by omega)]
        rw [arRun, arStep, if_neg (by omega), if_neg (by omega), arRun]
        simp <;> omega
      · omega

theorem big (p : Bool) (a d : Nat) : Advance m446 cfg xy (p,a,d+2) := by
  have h : More m446 (family p a 0 (d+2)) (family p (1+p.toNat) (a+3) d) := by
    cases p
    · exact (even02 a d).more (by omega)
    · exact (odd02 a d).more (by omega)
  by_cases cmp : a+3 ≤ d
  · apply Advance.move (p,1+p.toNat+3*(a+3),d-(a+3)) 1
    · have k := diagonal p (1+p.toNat) 0 (d-(a+3)) (a+3)
      rw [Nat.zero_add, Nat.sub_add_cancel cmp] at k
      exact h.extend k
    · cases p <;> simp only [arRun, arStep, xy, Bool.toNat]
      all_goals split <;> try omega
      all_goals split <;> simp <;> omega
    · omega
  · have k := diagonal p (1+p.toNat) (a+2-d+1) 0 d
    rw [Nat.zero_add, show a+2-d+1+d = a+3 by omega] at k
    have f := h.extend k
    apply Advance.move (!p,2+2*p.toNat+3*d,a+2-d) 1
    · have r : More m446 (family p (1+p.toNat+3*d) (a+2-d+1) 0)
                          (family (!p) (2+2*p.toNat+3*d) 0 (a+2-d)) := by
        cases p with
        | false =>
          rw [show 2+2*false.toNat+3*d = (1+false.toNat+3*d)+1 by simp [Bool.toNat]; omega]
          exact (even10 _ _).more (by omega)
        | true =>
          rw [show 2+2*true.toNat+3*d = (1+true.toNat+3*d)+2 by simp [Bool.toNat]; omega]
          exact (odd10 _ _).more (by omega)
      exact f.trans r
    · cases p <;> simp only [arRun, arStep, xy, Bool.toNat, Bool.not_true, Bool.not_false]
      all_goals split <;> try omega
      all_goals split <;> simp <;> omega
    · omega

theorem advance (x : Label) : Advance m446 cfg xy x := by
  rcases x with ⟨p,a,_|_|d⟩
  · exact finish p a
  · exact single p a
  · exact big p a d

theorem equivalent (x : Label) : Halts m446 (cfg x) ↔ Hit (xy x) :=
  equiv _ _ _ (fun _ h => by contradiction) advance x

theorem line446 : Halts m446 blank ↔ ReachesDiagonal 1 9 := by
  have begin446 : R m446 blank 127 (cfg (false,4,1)) := entry446
  exact begin446.halts.trans ((equivalent _).trans (hit_iff_diagonal 1 9 (by omega) (by omega)))
end Line446
end Ternary
