import Line446
namespace Ternary.Line468
open Cfg Q

def family (k m f : Nat) : Cfg :=
  go (t0 (ones (2*m) (t0 (ones (2*k) nilT)))) D (t1 (ones f nilT))
def cfg (x : Label) := family (x.2.1+1) (x.2.2+1) (2+3*x.1.toNat)
def xy : Label → Pair
  | (false,a,b) => (a+2,b+2)
  | (true,a,b) => (b+2,a+3)
def Weak (x y : Cfg) := ∃ t, R m468 x t y
theorem Weak.thenMore {x y z : Cfg} (w : Weak x y) (h : More m468 y z) : More m468 x z := by
  have ⟨i, ri⟩ := w
  have ⟨j,hj,rj⟩ := h
  exact ⟨i+j,by omega,ri.trans rj⟩

theorem basic (k f : Nat) :
    More m468 (family (k+1) 1 f) (family 0 (k+1) (f+3)) := by
  unfold family
  rw [show ones (2*0) nilT = nilT by rfl, pad0]
  exact (boundary f k).more (by omega)

theorem ends (f : Nat) : Halts m468 (family 0 1 f) := by
  unfold family
  rw [show ones (2*0) nilT = nilT by rfl, pad0]
  exact ⟨6,stopOne f⟩

theorem twoE (j : Nat) :
    More m468 (family 0 2 (2*j+4)) (family (j+4) 1 2) := by
  unfold family
  rw [show ones (2*0) nilT = nilT by rfl, pad0]
  exact (twoEven j).more (by omega)

theorem twoO (j : Nat) :
    More m468 (family 0 2 (2*j+5)) (family (j+3) 3 5) := by
  unfold family
  rw [show ones (2*0) nilT = nilT by rfl, pad0]
  exact (twoOdd j).more (by omega)

theorem manyE (j v : Nat) :
    More m468 (family 0 (v+3) (2*j+4)) (family (v+1) (j+4) 5) := by
  unfold family
  rw [show ones (2*0) nilT = nilT by rfl, pad0]
  exact (largeEven j v).more (by omega)

theorem manyO (j v : Nat) :
    More m468 (family 0 (v+3) (2*j+5)) (family (v+1) (j+5) 2) := by
  unfold family
  rw [show ones (2*0) nilT = nilT by rfl, pad0]
  exact (largeOdd j v).more (by omega)

theorem diagonal (a b f d : Nat) :
    Weak (family (a+d) (b+1+d) f) (family a (b+1) (f+6*d)) := by
  induction d generalizing f with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    have ⟨t, h⟩ := ih (f+6)
    have u : R m468 (family (a+d+1) (b+1+d+1) f) (18+12*(a+d)+12*(b+d))
                      (family (a+d) (b+1+d) (f+6)) := by
      rw [show b+1+d = b+d+1 by omega]
      exact drain _ _ _
    rw [show f+6*(d+1) = f+6+6*d by omega]
    exact ⟨_,u.trans h⟩

theorem towardLeft (p : Bool) (b d : Nat) :
    More m468 (cfg (p,b+d,b)) (family 0 (d+1) (2+3*p.toNat+6*b+3)) := by
  have k := diagonal (d+1) 0 (2+3*p.toNat) b
  rw [show d+1+b = b+d+1 by omega, show 0+1+b = b+1 by omega] at k
  exact k.thenMore (basic d _)

theorem towardRight (p : Bool) (a d : Nat) :
    Weak (cfg (p,a,a+d+1)) (family 0 (d+1) (2+3*p.toNat+6*(a+1))) := by
  have k := diagonal 0 d (2+3*p.toNat) (a+1)
  rw [Nat.zero_add, show d+1+(a+1) = a+d+1+1 by omega] at k
  exact k

theorem equal (p : Bool) (a : Nat) : Advance m468 cfg xy (p,a,a) := by
  have ⟨_,_,h⟩ := towardLeft p a 0
  refine Or.inl ⟨h.halts.mpr (ends _),2,?_⟩
  cases p <;> rw [xy, arRun, arStep, if_neg (by omega)]
  · rw [if_pos (by omega), arRun, arStep, if_pos (by omega), arRun]
  · rw [if_neg (by omega), arRun, arStep, if_pos (by omega), arRun]

theorem adjacent (p : Bool) (a : Nat) : Advance m468 cfg xy (p,a,a+1) := by
  have ⟨_,h⟩ := towardRight p a 0
  refine Or.inl ⟨h.halts.mpr (ends _),2,?_⟩
  cases p <;> rw [xy, arRun, arStep, if_neg (by omega)]
  · rw [if_neg (by omega), arRun, arStep, if_pos (by omega), arRun]
  · rw [if_pos (by omega), arRun, arStep, if_pos (by omega), arRun]

theorem closeLeft (p : Bool) (b : Nat) : Advance m468 cfg xy (p,b+1,b) := by
  have h := towardLeft p b 1
  cases p with
  | false =>
    apply Advance.move (true,3*b+2,2) 2
    · rw [show 2+3*false.toNat+6*b+3 = 2*(3*b)+5 by simp [Bool.toNat]; omega] at h
      exact h.trans (twoO (3*b))
    · rw [xy, xy, arRun, arStep, if_neg (by omega), if_pos (by omega)]
      rw [arRun, arStep, if_neg (by omega), if_neg (by omega), arRun]
      simp <;> omega
    · omega
  | true =>
    apply Advance.move (false,3*b+5,0) 1
    · rw [show 2+3*true.toNat+6*b+3 = 2*(3*b+2)+4 by simp [Bool.toNat]; omega] at h
      exact h.trans (twoE (3*b+2))
    · rw [xy, xy, arRun, arStep, if_neg (by omega), if_neg (by omega), arRun]
      simp <;> omega
    · omega

theorem closeRight (p : Bool) (a : Nat) : Advance m468 cfg xy (p,a,a+2) := by
  have h := towardRight p a 1
  cases p with
  | false =>
    apply Advance.move (false,3*a+5,0) 1
    · rw [show 2+3*false.toNat+6*(a+1) = 2*(3*a+2)+4 by simp [Bool.toNat]; omega] at h
      exact h.thenMore (twoE (3*a+2))
    · rw [xy, xy, arRun, arStep, if_neg (by omega), if_neg (by omega), arRun]
      simp <;> omega
    · omega
  | true =>
    apply Advance.move (true,3*a+5,2) 2
    · rw [show 2+3*true.toNat+6*(a+1) = 2*(3*a+3)+5 by simp [Bool.toNat]; omega] at h
      exact h.thenMore (twoO (3*a+3))
    · rw [xy, xy, arRun, arStep, if_neg (by omega), if_pos (by omega)]
      rw [arRun, arStep, if_neg (by omega), if_neg (by omega), arRun]
      simp <;> omega
    · omega

theorem farLeft (p : Bool) (b d : Nat) : Advance m468 cfg xy (p,b+(d+2),b) := by
  have h := towardLeft p b (d+2)
  cases p with
  | false =>
    apply Advance.move (false,d,3*b+4) 1
    · rw [show 2+3*false.toNat+6*b+3 = 2*(3*b)+5 by simp [Bool.toNat]; omega] at h
      exact h.trans (manyO (3*b) d)
    · rw [xy, xy, arRun, arStep, if_neg (by omega), if_pos (by omega), arRun]
      simp <;> omega
    · omega
  | true =>
    apply Advance.move (true,d,3*b+5) 1
    · rw [show 2+3*true.toNat+6*b+3 = 2*(3*b+2)+4 by simp [Bool.toNat]; omega] at h
      exact h.trans (manyE (3*b+2) d)
    · rw [xy, xy, arRun, arStep, if_neg (by omega), if_neg (by omega), arRun]
      simp <;> omega
    · omega

theorem farRight (p : Bool) (a d : Nat) : Advance m468 cfg xy (p,a,a+(d+2)+1) := by
  have h := towardRight p a (d+2)
  cases p with
  | false =>
    apply Advance.move (true,d,3*a+5) 1
    · rw [show 2+3*false.toNat+6*(a+1) = 2*(3*a+2)+4 by simp [Bool.toNat]; omega] at h
      exact h.thenMore (manyE (3*a+2) d)
    · rw [xy, xy, arRun, arStep, if_neg (by omega), if_neg (by omega), arRun]
      simp <;> omega
    · omega
  | true =>
    apply Advance.move (false,d,3*a+7) 1
    · rw [show 2+3*true.toNat+6*(a+1) = 2*(3*a+3)+5 by simp [Bool.toNat]; omega] at h
      exact h.thenMore (manyO (3*a+3) d)
    · rw [xy, xy, arRun, arStep, if_neg (by omega), if_pos (by omega), arRun]
      simp <;> omega
    · omega

theorem advance (x : Label) : Advance m468 cfg xy x := by
  rcases x with ⟨p,a,b⟩
  by_cases h : b ≤ a
  · by_cases h0 : a = b
    · subst a; exact equal p b
    by_cases h1 : a = b+1
    · subst a; exact closeLeft p b
    have k := farLeft p b (a-b-2)
    rwa [show b + (a-b-2+2) = a by omega] at k
  · by_cases h1 : b = a+1
    · subst b; exact adjacent p a
    by_cases h2 : b = a+2
    · subst b; exact closeRight p a
    have k := farRight p a (b-a-3)
    rwa [show a+(b-a-3+2)+1 = b by omega] at k

theorem equivalent (x : Label) : Halts m468 (cfg x) ↔ Hit (xy x) :=
  equiv _ _ _ (fun _ h => by contradiction) advance x

theorem line468 : Halts m468 blank ↔ ReachesDiagonal 4 2 := by
  have begin468 : R m468 blank 76 (cfg (false,2,0)) := entry468
  exact begin468.halts.trans ((equivalent _).trans (hit_iff_diagonal 4 2 (by omega) (by omega)))
end Ternary.Line468

#print axioms Ternary.Line446.line446
#print axioms Ternary.Line468.line468
