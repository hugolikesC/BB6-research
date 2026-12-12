import Depth

/-!
  Auxiliary arithmetic statements for Team B.
  An inverse history descends to a smaller residue.
  After three blocks of L letters, 2*(x+y) < 3^L improves by one trit.
  A forced last A-run has a specific nontrivial cofactor.
-/
namespace TeamB
open Ternary

variable {m n t d j k i a x y X Y U V : Nat} {w : Word}

theorem Anc.down (p : Anc i m n) (hm : m = X + 3^i*U) (hn : n = Y + 3^i*V) :
    Anc i X Y := by
  induction p generalizing X Y U V with
  | nil => exact .nil
  | @a j x y _ ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hm hn
    have hY : Y = 3*(Y/3) := by omega
    rw [hY]
    exact .a (ih (U:=3*U+V) (V:=V)
      (by rw [Nat.mul_add, Nat.mul_left_comm (3^j) 3 U]; omega) (by omega))
  | @b j x y _ ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at hm hn
    have hX : X = 3*(X/3)+1 := by omega
    rw [hX]
    exact .b (ih (U:=U) (V:=U+3*V)
      (by omega) (by rw [Nat.mul_add, Nat.mul_left_comm (3^j) 3 V]; omega))

theorem lower_residue (ht : 0 < t) (hj : j ≤ depth t d)
    (hr : 0 < t%3^j) : j ≤ depth (t%3^j) d := by
  have p := (depth_iff ht).mp hj
  have h := Nat.mod_add_div t (3^j)
  exact (depth_iff hr).mpr (p.down (U:=t/3^j) (V:=t/3^j) h.symm (by omega))

-- Disjoint cases are not required. The first two alternatives describe
-- pure blocks, and the third is the contraction supplied by a mixed pair.
theorem Anc.block (p : Anc (j+1+i) x y) (hy : 1 ≤ y) :
    ∃ u v, Anc i u v ∧ 1 ≤ v ∧
    ((y = 3^(j+1)*v ∧ 3*v ≤ y ∧ 2*u+v = 2*x+y) ∨
     (2*x+1 = 3^(j+1)*(2*u+1) ∧ 3*u+1 ≤ x ∧ u+2*v ≤ x+2*y) ∨
     3*(u+v) ≤ 2*(x+y)) := by
  induction j generalizing x y with
  | zero =>
    rw [show 0+1+i=i+1 by omega] at p
    cases p with
    | a q => exact ⟨_,_,q,by omega,.inl ⟨rfl,by omega,by omega⟩⟩
    | b q => exact ⟨_,_,q,by omega,.inr (.inl ⟨by simp; omega,by omega,by omega⟩)⟩
  | succ j ih =>
    rw [show j+1+1+i=(j+1+i)+1 by omega] at p
    cases p with
    | a q =>
      obtain ⟨u,v,r,hv,h⟩ := ih q (by omega)
      refine ⟨u,v,r,hv,?_⟩
      rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|h
      · exact .inl ⟨by rw [Nat.pow_succ', Nat.mul_assoc, ← h₁],
          by omega,by omega⟩
      · exact .inr (.inr (by omega))
      · exact .inr (.inr (by omega))
    | b q =>
      obtain ⟨u,v,r,hv,h⟩ := ih q (by omega)
      refine ⟨u,v,r,hv,?_⟩
      rcases h with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|h
      · exact .inr (.inr (by omega))
      · exact .inr (.inl ⟨by rw [Nat.pow_succ', Nat.mul_assoc, ← h₁]; omega,
          by omega,by omega⟩)
      · exact .inr (.inr (by omega))

theorem Anc.contract (p : Anc (j+1+i) x y) (hy : 1 ≤ y)
    (hs : 2*(x+y) < 3^(j+1)) :
    ∃ u v, Anc i u v ∧ 1 ≤ v ∧ 3*(u+v) ≤ 2*(x+y) := by
  obtain ⟨u,v,r,hv,h⟩ := p.block hy
  refine ⟨u,v,r,hv,?_⟩
  rcases h with ⟨h₁,_,_⟩|⟨h₁,_,_⟩|h
  · have := Nat.mul_le_mul_left (3^(j+1)) hv
    rw [Nat.mul_one] at this
    omega
  · have := Nat.mul_le_mul_left (3^(j+1)) (by omega : 1 ≤ 2*u+1)
    rw [Nat.mul_one] at this
    omega
  · exact h

def budget : Nat → Nat
| 0 => 0
| l+1 => 3*(l+1)+budget l

theorem budget_twice (l : Nat) : 2*budget l=3*l*(l+1) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [budget, Nat.mul_add 3 l 1, Nat.add_mul, Nat.mul_add (3*l) (l+1) 1]
    omega

theorem Anc.height (p : Anc i x y) (hy : 1 ≤ y) (hs : 2*(x+y)<3^k) :
    i < budget k := by
  induction k generalizing i x y with
  | zero => simp at hs; omega
  | succ k ih =>
    rw [budget]
    apply Nat.lt_of_not_ge
    intro h
    have hi : i = k+1+(k+1+(k+1+(i-3*(k+1)))) := by omega
    rw [hi] at p
    obtain ⟨u,v,r,hv,h₁⟩ := p.contract hy hs
    obtain ⟨a,b,q,hb,h₂⟩ := r.contract hv (by omega)
    obtain ⟨c,d,s,hd,h₃⟩ := q.contract hb (by omega)
    rw [Nat.pow_succ] at hs
    have := ih s hd (by omega)
    omega

theorem depth_upper (ht : 0 < t) (hd : d ≤ 1) (hs : t < 3^a) :
    2*depth t d < 3*(a+2)*(a+3) := by
  have h := (depth_iff ht).mp (Nat.le_refl (depth t d))
  have r := h.height (k:=a+2) (by omega)
    (by rw [Nat.pow_add]; omega)
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left r (by decide : 0<2)) (budget_twice (a+2))

theorem gap (ht : 0 < t) (hd : d ≤ 1) (hj : j ≤ depth t d)
    (hr : 0 < t%3^j) (hs : t%3^j < 3^a) :
    2*j < 3*(a+2)*(a+3) := by
  have := lower_residue ht hj hr
  have := depth_upper hr hd hs
  omega

-- The exceptional residue 1 is the only image of B in the first coordinate.
def UnitRule (m n : Nat) : Prop :=
  m%3=1 ∨ ∃ i q, n = 3^(i+1)*q ∧ q%3≠0 ∧ 2≤q ∧ (m+q)%3=1

theorem UnitRule.next (s : UnitRule m n) (hm : m>n) (hn : n≥2) :
    UnitRule (m-n) (3*n) := by
  rcases s with h|⟨i,q,r,hq,b,u⟩
  · by_cases e : n%3=0
    · exact .inl (by omega)
    · exact .inr ⟨0,n,rfl,e,hn,by omega⟩
  · have e : n%3=0 := by rw [r,Nat.pow_succ',Nat.mul_assoc]; omega
    exact .inr ⟨i+1,q,by rw [Nat.pow_succ',Nat.mul_assoc,← r],hq,b,by omega⟩

theorem Path.unitRule (p : Path m n w t d) (s : UnitRule m n) (hn : 2≤n) :
    UnitRule t (t+d) := by
  induction p with
  | stop => exact s
  | a h _ ih => exact ih (s.next h hn) (by omega)
  | b h _ ih => exact ih (.inl (by omega)) (by omega)

theorem UnitRule.final (s : UnitRule t (t+d)) (hd : d≤1)
    {r q : Nat} (h : t+d=3^(r+1)*q) (hq : q%3≠0) :
    2≤q ∧ q%3=1+d := by
  have ht : (t+d)%3=0 := by rw [h,Nat.pow_succ',Nat.mul_assoc]; omega
  rcases s with e|⟨i,p,hp,hp',hp2,hu⟩
  · omega
  have eq : 3^(r+1)*q=3^(i+1)*p := h.symm.trans hp
  have pos (a : Nat) : 0<3^a := Nat.pow_pos (by decide)
  rcases Nat.lt_trichotomy i r with g|g|g
  · rw [show r+1=i+1+(r-i-1+1) by omega,Nat.pow_add 3 (i+1) (r-i-1+1),Nat.mul_assoc] at eq
    have he := Nat.mul_left_cancel (pos _) eq
    rw [Nat.pow_succ',Nat.mul_assoc] at he
    omega
  · subst i
    have he := Nat.mul_left_cancel (pos _) eq
    omega
  · rw [show i+1=r+1+(i-r-1+1) by omega,Nat.pow_add 3 (r+1) (i-r-1+1),Nat.mul_assoc] at eq
    have he := Nat.mul_left_cancel (pos _) eq
    rw [Nat.pow_succ',Nat.mul_assoc] at he
    omega

def DigitConditions (t d : Nat) : Prop :=
  Exceptional t d ∧
  (∀ a, t < 3^a → 2*depth t d < 3*(a+2)*(a+3)) ∧
  (∀ j a, j ≤ depth t d → 0 < t%3^j → t%3^j < 3^a → 2*j < 3*(a+2)*(a+3)) ∧
  (∀ r q, t+d=3^(r+1)*q → q%3≠0 → 2≤q ∧ q%3=1+d)

theorem more {m n : Nat} (p : Detailed m n) (hs : m%3=1) (hn : 2≤n) :
    ∃ t d, DigitConditions t d := by
  obtain ⟨t,d,_,e,h,_⟩ := p
  have ht : 0<t := Nat.lt_of_lt_of_le (by decide) e.1
  have hd := e.2.1
  exact ⟨t,d,e,fun _ => depth_upper ht hd,fun _ _ => gap ht hd,
    fun _ _ => (h.unitRule (.inl hs) hn).final hd⟩

theorem digits446 (h : Halts m446 blank) : ∃ t d, DigitConditions t d :=
  more (detailed446 h) (by decide) (by decide)

theorem digits468 (h : Halts m468 blank) : ∃ t d, DigitConditions t d :=
  more (detailed468 h) (by decide) (by decide)

#print axioms TeamB.Anc.down
#print axioms TeamB.depth_upper
#print axioms TeamB.gap
#print axioms TeamB.UnitRule.final
#print axioms TeamB.digits446
#print axioms TeamB.digits468
end TeamB
