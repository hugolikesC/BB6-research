import Digits

/-!
  Team B. Soundness of the inverse replay criterion and a conditional
  strengthening after a finite prefix. The two large prefixes are
  established by external integer computation, not by this Lean file.
-/
namespace TeamB
open Ternary

inductive Segment : Nat → Nat → Nat → Nat → Nat → Prop
| nil (m n : Nat) : Segment m n 0 m n
| a {m n k x y : Nat} (h : m>n)
    (p : Segment (m-n) (3*n) k x y) : Segment m n (k+1) x y
| b {m n k x y : Nat} (h : n>m+1)
    (p : Segment (3*m+1) (n-m) k x y) : Segment m n (k+1) x y

variable {m n x y t d K b c i : Nat} {w : Word}

theorem Segment.append (p : Segment m n K x y) {l u v : Nat}
    (q : Segment x y l u v) : Segment m n (K+l) u v := by
  induction p with
  | nil => rwa [Nat.zero_add]
  | a h _ ih => rw [Nat.succ_add]; exact .a h (ih q)
  | b h _ ih => rw [Nat.succ_add]; exact .b h (ih q)

theorem Segment.tail (p : Segment m n K x y) (q : Path m n w t d) :
    ∃ v, Path x y v t d ∧ w.length=K+v.length := by
  induction p generalizing w with
  | nil => exact ⟨w,q,by omega⟩
  | a h _ ih =>
    cases q with
    | stop _ _ hd => omega
    | a _ r =>
      obtain ⟨v,hv,e⟩ := ih r
      exact ⟨v,hv,by rw [List.length_cons]; omega⟩
    | b g _ => omega
  | b h _ ih =>
    cases q with
    | stop _ _ hd => omega
    | b _ r =>
      obtain ⟨v,hv,e⟩ := ih r
      exact ⟨v,hv,by rw [List.length_cons]; omega⟩
    | a g _ => omega

-- Unnormalized inverse applied to terminal coordinates (2*x+1,2*y).
-- Under the margin hypothesis the subtraction on B never truncates.
def backward : Word → Nat → Nat → Nat × Nat
  | [],x,y => (2*x+1,2*y)
  | false::v,x,y =>
    let z := backward v x y
    (3*z.1+z.2,z.2)
  | true::v,x,y =>
    let z := backward v x y
    (z.1,z.1+3*z.2-3*3^v.length)

theorem backward_margin {a : Nat} (ha : 3^w.length ≤ a)
    (hx : 3*a ≤ 2*x+1) (hy : 4*a ≤ 2*y) :
    3*a ≤ (backward w x y).1 ∧ 4*a ≤ (backward w x y).2 := by
  induction w with
  | nil => exact ⟨hx,hy⟩
  | cons l v ih =>
    rw [List.length_cons,Nat.pow_succ'] at ha
    have ⟨h₁,h₂⟩ := ih (by omega)
    cases l <;> simp only [backward] <;> omega

private theorem pEven (a z : Nat) : a*(2*z)=2*(a*z) := Nat.mul_left_comm _ _ _
private theorem pOdd (a z : Nat) : a*(2*z+1)=2*(a*z)+a := by
  rw [Nat.mul_add, Nat.mul_one, pEven]
private theorem pThree (a z : Nat) : a*(3*z)=3*(a*z) := Nat.mul_left_comm _ _ _

theorem accept_inverse (hm : 1≤m) (hn : 2≤n)
    (hx : 3*3^w.length ≤ 2*x+1) (hy : 4*3^w.length ≤ 2*y)
    (ex : (backward w x y).1 = 3^w.length*(2*m+1))
    (ey : (backward w x y).2 = 3^w.length*(2*n)) :
    Segment m n w.length x y := by
  induction w generalizing m n with
  | nil =>
    simp [backward] at ex ey
    rw [show m=x by omega,show n=y by omega]
    exact .nil _ _
  | cons l v ih =>
    rw [List.length_cons,Nat.pow_succ'] at hx hy ex ey
    rw [Nat.mul_assoc, pOdd] at ex
    rw [Nat.mul_assoc, pEven] at ey
    have mx : 3*3^v.length ≤ 2*x+1 := by omega
    have my : 4*3^v.length ≤ 2*y := by omega
    have ⟨h₁,h₂⟩ := backward_margin (w:=v) (Nat.le_refl _) mx my
    cases l <;> simp only [backward] at ex ey
    · have g : m>n := by
        apply Nat.lt_of_not_ge
        intro bad
        have := Nat.mul_le_mul_left (3^v.length) bad
        have hp : 0 < 3^v.length := Nat.pow_pos (by decide)
        omega
      exact .a g (ih (by omega) (by omega) mx my (by rw [pOdd,Nat.mul_sub]; omega)
        (by rw [pEven,pThree]; omega))
    · have g : n>m+1 := by
        apply Nat.lt_of_not_ge
        intro bad
        have t₁ := Nat.mul_le_mul_left (3^v.length) bad
        rw [Nat.mul_add,Nat.mul_one] at t₁
        have hp : 0 < 3^v.length := Nat.pow_pos (by decide)
        omega
      exact .b g (ih (by omega) (by omega) mx my
        (by rw [pOdd,Nat.mul_add,Nat.mul_one,pThree]; omega)
        (by rw [pEven,Nat.mul_sub]; omega))

def CheckedPrefix (m n K b : Nat) : Prop :=
  ∃ x y, Segment m n K x y ∧ x < 2^b ∧ y < 2^b

def Adjusted (c : Nat) : Prop :=
  ∃ t d, Exceptional t d ∧ t^83 * 3^c < 3^(20*depth t d)

theorem bit_height (hx : x < 2^b) (hy : y < 2^b) (hi : 83*(b+1) ≤ 84*i) :
    H x y ^ 83 < 76^83 * 3^(53*i) := by
  have hh : H x y < 76 * 2^(b+1) := by
    rw [Nat.pow_succ]
    unfold H
    omega
  have hp := Nat.pow_lt_pow_left hh (by decide : 83≠0)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (b+1)] at hp
  have h := Nat.pow_le_pow_right (by decide : 0<2) hi
  rw [Nat.pow_mul 2 84 i] at h
  have h₂ : 2^84 ≤ 3^53 := by decide +kernel
  have h₃ := Nat.le_trans h (Nat.pow_le_pow_left h₂ i)
  rw [← Nat.pow_mul] at h₃
  exact Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_left _ h₃)

theorem after_prefix (h : Detailed m n) (p : CheckedPrefix m n K b)
    (hi : 83*(b+1) ≤ 84*i) (hc : c+53*i ≤ 20*K) : Adjusted c := by
  obtain ⟨t,d,w,e,q,_,_,hz,_⟩ := h
  obtain ⟨x,y,u,hx,hy⟩ := p
  obtain ⟨v,r,he⟩ := u.tail q
  have h₁ := r.power (bit_height hx hy hi)
  have hp : 0<3^c := Nat.pow_pos (by decide)
  have h₂ := Nat.mul_lt_mul_of_pos_right h₁ hp
  rw [← Nat.pow_add] at h₂
  exact ⟨t,d,e,Nat.lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem adjusted446 (p : CheckedPrefix 1 9 67108864 20562828)
    (h : Halts m446 blank) : Adjusted 265321478 :=
  after_prefix (i:=(83*(20562828+1)+83)/84) (detailed446 h) p
    (by decide +kernel) (by decide +kernel)

theorem adjusted468 (p : CheckedPrefix 4 2 67108864 20563570)
    (h : Halts m468 blank) : Adjusted 265282629 :=
  after_prefix (i:=(83*(20563570+1)+83)/84) (detailed468 h) p
    (by decide +kernel) (by decide +kernel)

#print axioms TeamB.Segment.append
#print axioms TeamB.accept_inverse
#print axioms TeamB.after_prefix
#print axioms TeamB.adjusted446
#print axioms TeamB.adjusted468
end TeamB
