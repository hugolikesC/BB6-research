import Vertical
namespace Ternary

-- Covering predicates will concern true safety, with positive coordinates.
def Safe (m n : Nat) := 0 < m ∧ 0 < n ∧ ¬ReachesDiagonal m n

theorem Safe.left {m n : Nat} (h : Safe m n) (gt : m > n) : Safe (m-n) (3*n) := by
  rcases h with ⟨hm, hn, nh⟩
  exact ⟨by omega,by omega,fun r => nh (.left gt r)⟩

theorem Safe.right {m n : Nat} (h : Safe m n) (gt : n > m+1) : Safe (3*m+1) (n-m) := by
  rcases h with ⟨hm, hn, nh⟩
  exact ⟨by omega,by omega,fun r => nh (.right gt r)⟩

def Grid (x y a b c d : Nat) : Prop :=
  ∀ i j : Nat, Safe (x + i*a + j*c) (y + i*b + j*d)

namespace Grid

theorem shift {x y a b c d : Nat} (h : Grid x y a b c d) (u v : Nat) :
    Grid (x+u*a+v*c) (y+u*b+v*d) a b c d := by
  intro i j
  have g := h (u+i) (v+j)
  simp only [Nat.add_mul] at g
  rwa [show x+u*a+v*c+i*a+j*c = x+(u*a+i*a)+(v*c+j*c) by omega,
       show y+u*b+v*d+i*b+j*d = y+(u*b+i*b)+(v*d+j*d) by omega]

theorem leftBase {x y a b c d : Nat} (h : Grid x y a b c d)
    (gt : b < a) : ∃ z w, z > w ∧ Grid z w a b c d := by
  have k := h.shift (y+1) 0
  have lt := Nat.mul_le_mul_left (y+1) gt
  rw [Nat.mul_succ] at lt
  simp only [Nat.zero_mul,Nat.add_zero] at k
  exact ⟨_,_,by omega,k⟩

theorem rightBase {x y a b c d : Nat} (h : Grid x y a b c d)
    (gt : c < d) : ∃ z w, w > z+1 ∧ Grid z w a b c d := by
  have k := h.shift 0 (x+2)
  have lt := Nat.mul_le_mul_left (x+2) gt
  rw [Nat.mul_succ] at lt
  simp only [Nat.zero_mul,Nat.add_zero] at k
  exact ⟨_,_,by omega,k⟩

theorem left {x y a b c d : Nat} (h : Grid x y a b c d)
    (gt : b < a) (ge : d ≤ c) : ∃ z w, Grid z w (a-b) (3*b) (c-d) (3*d) := by
  have ⟨s,t,st,g⟩ := leftBase h gt
  refine ⟨s-t,3*t,?_⟩
  intro i j
  have k := Nat.mul_le_mul_left i (Nat.le_of_lt gt)
  have l := Nat.mul_le_mul_left j ge
  have m := (g i j).left (by omega)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_left_comm i 3,Nat.mul_left_comm j 3]
  rw [show s-t+(i*a-i*b)+(j*c-j*d) = s+i*a+j*c-(t+i*b+j*d) by omega,
      show 3*t+3*(i*b)+3*(j*d) = 3*(t+i*b+j*d) by omega]
  exact m

theorem right {x y a b c d : Nat} (h : Grid x y a b c d)
    (ge : a ≤ b) (gt : c < d) : ∃ z w, Grid z w (3*a) (b-a) (3*c) (d-c) := by
  have ⟨s,t,st,g⟩ := rightBase h gt
  refine ⟨3*s+1,t-s,?_⟩
  intro i j
  have k := Nat.mul_le_mul_left i ge
  have l := Nat.mul_le_mul_left j (Nat.le_of_lt gt)
  have m := (g i j).right (by omega)
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_left_comm i 3,Nat.mul_left_comm j 3]
  rw [show t-s+(i*b-i*a)+(j*d-j*c) = t+i*b+j*d-(s+i*a+j*c) by omega,
      show 3*s+1+3*(i*a)+3*(j*c) = 3*(s+i*a+j*c)+1 by omega]
  exact m

-- A straddling grid contains a diagonal ray on the A side, hence becomes vertical.
theorem straddle {x y a b c d : Nat} (h : Grid x y a b c d)
    (gt : b < a) (ge : c ≤ d) (det : b*c < a*d) : False := by
  have ⟨s,t,st,g⟩ := leftBase h gt
  have p := Nat.mul_le_mul_left a ge
  have q := Nat.mul_le_mul_right c (Nat.le_of_lt gt)
  have r := Nat.mul_le_mul_left b ge
  have u := Nat.mul_le_mul_right d (Nat.le_of_lt gt)
  have ex : (d-c)*a+(a-b)*c = a*d-b*c := by
    rw [Nat.mul_comm (d-c), Nat.mul_sub, Nat.sub_mul]; omega
  have ey : (d-c)*b+(a-b)*d = a*d-b*c := by
    rw [Nat.mul_comm (d-c), Nat.mul_sub, Nat.sub_mul]; omega
  obtain ⟨j,_,halt⟩ := Vertical.vertical_halts (s-t) (3*t) (3*(a*d-b*c)) 0
    (by omega) (by omega)
  have f := g (j*(d-c)) (j*(a-b))
  simp only [Nat.mul_assoc] at f
  rw [Nat.add_assoc s,Nat.add_assoc t,← Nat.mul_add,← Nat.mul_add,ex,ey] at f
  have bad := (f.left (by omega)).2.2
  rw [Nat.mul_comm (3*(a*d-b*c)) j, Nat.mul_left_comm j 3, ← Nat.mul_add] at halt
  rw [Nat.add_sub_add_right] at bad
  exact bad halt

-- 4 * (sum products) / det decreases by at least 1 per same-side update.
theorem desc {s t u v N e : Nat}
    (hs : 2*u ≤ 3*s) (ht : 2*v ≤ 3*t)
    (_pos : 0 < e) (small : e ≤ s*t)
    (bound : 4*(s*t) ≤ (N+1)*e) :
    4*(u*v) ≤ N*(3*e) := by
  have h := Nat.mul_le_mul hs ht
  rw [Nat.mul_assoc 2 u _, Nat.mul_left_comm u 2 v, ← Nat.mul_assoc 2 2,
      Nat.mul_assoc 3 s _, Nat.mul_left_comm s 3 t, ← Nat.mul_assoc 3 3] at h
  rw [Nat.succ_mul N e] at bound
  rw [Nat.mul_left_comm N 3 e]
  omega

theorem exclude (N : Nat) (x y a b c d : Nat)
    (h : Grid x y a b c d) (det : b*c < a*d)
    (bound : 4*((a+b)*(c+d)) ≤ N*(a*d-b*c)) : False := by
  have small : a*d-b*c ≤ (a+b)*(c+d) := by
    have g := Nat.mul_le_mul (Nat.le_add_right a b) (Nat.le_add_left d c)
    omega
  induction N generalizing x y a b c d with
  | zero => rw [Nat.zero_mul] at bound; omega
  | succ N ih =>
    by_cases l : b < a
    · by_cases r : c ≤ d
      · exact straddle h l r det
      obtain ⟨z,w,g⟩ := left h l (by omega : d ≤ c)
      have de : (a-b)*(3*d) - 3*b*(c-d) = 3*(a*d-b*c) := by
        have p := Nat.mul_le_mul_right d (Nat.le_of_lt l)
        have q := Nat.mul_le_mul_left b (by omega : d ≤ c)
        rw [Nat.mul_left_comm (a-b) 3,Nat.sub_mul,Nat.mul_assoc 3 b,Nat.mul_sub b]
        omega
      have dd : 3*b*(c-d) < (a-b)*(3*d) := by omega
      have ne := desc (s:=a+b) (t:=c+d) (u:=a-b+3*b) (v:=c-d+3*d)
        (by omega) (by omega) (by omega) small bound
      have sb : (a-b)*(3*d) - 3*b*(c-d) ≤ (a-b+3*b)*(c-d+3*d) := by
        have t := Nat.mul_le_mul (Nat.le_add_right (a-b) (3*b)) (Nat.le_add_left (3*d) (c-d))
        omega
      rw [← de] at ne
      exact ih z w _ _ _ _ g dd ne sb
    · have r : c < d := by
        apply Classical.byContradiction; intro w
        have e := Nat.mul_le_mul (show a ≤ b by omega) (show d ≤ c by omega)
        omega
      obtain ⟨z,w,g⟩ := right h (by omega : a ≤ b) r
      have de : 3*a*(d-c) - (b-a)*(3*c) = 3*(a*d-b*c) := by
        have p := Nat.mul_le_mul_right c (by omega : a ≤ b)
        have q := Nat.mul_le_mul_left a (Nat.le_of_lt r)
        rw [Nat.mul_left_comm (b-a) 3,Nat.sub_mul,Nat.mul_assoc 3 a,Nat.mul_sub a]
        omega
      have dd : (b-a)*(3*c) < 3*a*(d-c) := by omega
      have ne := desc (s:=a+b) (t:=c+d) (u:=3*a+(b-a)) (v:=3*c+(d-c))
        (by omega) (by omega) (by omega) small bound
      have sb : 3*a*(d-c) - (b-a)*(3*c) ≤ (3*a+(b-a))*(3*c+(d-c)) := by
        have t := Nat.mul_le_mul (Nat.le_add_right (3*a) (b-a)) (Nat.le_add_left (d-c) (3*c))
        omega
      rw [← de] at ne
      exact ih z w _ _ _ _ g dd ne sb

theorem dependent {x y a b c d : Nat} (h : Grid x y a b c d) :
    a*d = b*c := by
  have exc (x y a b c d : Nat) (h : Grid x y a b c d) (lt : b*c < a*d) : False := by
    let n := 4*((a+b)*(c+d))
    have one := Nat.mul_le_mul_left n (by omega : 1 ≤ a*d-b*c)
    rw [Nat.mul_one] at one
    exact exclude n x y a b c d h lt one
  by_cases k : b*c < a*d
  · exact False.elim (exc _ _ _ _ _ _ h k)
  by_cases l : a*d < b*c
  · have swap : Grid x y c d a b := by
      intro i j
      rw [Nat.add_right_comm x,Nat.add_right_comm y]
      exact h _ _
    rw [Nat.mul_comm a d,Nat.mul_comm b c] at l
    exact False.elim (exc _ _ _ _ _ _ swap l)
  omega

end Grid
end Ternary
#print axioms Ternary.Grid.dependent
