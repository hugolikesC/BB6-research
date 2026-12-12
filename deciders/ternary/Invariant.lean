import Narrow

namespace Ternary

structure Stable (S : Region) : Prop where
  safe : AllSafe S
  left : ∀ {x y}, S x y → x > y → S (x-y) (3*y)
  right : ∀ {x y}, S x y → y > x+1 → S (3*x+1) (y-x)

theorem Ray.shift {S : Region} {x y a b k : Nat} (h : Ray S x y a b k) (j : Nat) :
    Ray S (x+j*k*a) (y+j*k*b) a b k := by
  intro i
  have u := h (j+i)
  rw [Nat.add_mul j i k, Nat.add_mul, Nat.add_mul (j*k) (i*k) b] at u
  rwa [Nat.add_assoc x,Nat.add_assoc y]

theorem Ray.first {S : Region} {x y a b k : Nat} (h : Ray S x y a b k) : S x y := by
  simpa only [Nat.zero_mul,Nat.add_zero] using h 0

theorem Ray.left {S : Region} {x y a b k : Nat} (h : Ray S x y a b k)
    (st : Stable S) (xy : x > y) (ab : a ≥ b) :
    Ray S (x-y) (3*y) (a-b) (3*b) k := by
  intro i
  have ge := Nat.mul_le_mul_left (i*k) ab
  have m := st.left (h i) (by omega)
  rw [Nat.mul_sub,Nat.mul_left_comm (i*k) 3]
  rw [show x-y+(i*k*a-i*k*b) = x+i*k*a-(y+i*k*b) by omega,
      show 3*y+3*(i*k*b) = 3*(y+i*k*b) by omega]
  exact m

theorem Ray.right {S : Region} {x y a b k : Nat} (h : Ray S x y a b k)
    (st : Stable S) (xy : y > x+1) (ab : b ≥ a) :
    Ray S (3*x+1) (y-x) (3*a) (b-a) k := by
  intro i
  have ge := Nat.mul_le_mul_left (i*k) ab
  have m := st.right (h i) (by omega)
  rw [Nat.mul_sub,Nat.mul_left_comm (i*k) 3]
  rw [show y-x+(i*k*b-i*k*a) = y+i*k*b-(x+i*k*a) by omega,
      show 3*x+1+3*(i*k*a) = 3*(x+i*k*a)+1 by omega]
  exact m

theorem HasRay.left {S : Region} {a b : Nat} (h : HasRay S a b)
    (st : Stable S) (ab : b < a) : HasRay S (a-b) (3*b) := by
  obtain ⟨x,y,k,kp,r⟩ := h
  have m := Nat.mul_le_mul_left ((y+1)*k) ab
  rw [Nat.mul_succ] at m
  have u := Nat.mul_le_mul_left (y+1) kp
  rw [Nat.mul_one] at u
  exact ⟨_,_,k,kp,(r.shift (y+1)).left st (by omega) (by omega)⟩

theorem HasRay.right {S : Region} {a b : Nat} (h : HasRay S a b)
    (st : Stable S) (ab : a < b) : HasRay S (3*a) (b-a) := by
  obtain ⟨x,y,k,kp,r⟩ := h
  have m := Nat.mul_le_mul_left ((x+2)*k) ab
  rw [Nat.mul_succ] at m
  have u := Nat.mul_le_mul_left (x+2) kp
  rw [Nat.mul_one] at u
  exact ⟨_,_,k,kp,(r.shift (x+2)).right st (by omega) (by omega)⟩

theorem HasRay.normal {S : Region} {a b : Nat} (h : HasRay S (3*a) (3*b)) :
    HasRay S a b := by
  obtain ⟨x,y,k,kp,r⟩ := h
  refine ⟨x,y,k*3,by omega,?_⟩
  intro i
  simpa only [Nat.mul_assoc] using r i

theorem Safe.guard {x y : Nat} (h : Safe x y) : x > y ∨ y > x+1 := by
  apply Classical.byContradiction; intro h'
  exact h.2.2 (.stop (by omega))

theorem Stable.vertical {S : Region} (st : Stable S) {b : Nat} (p : 0 < b)
    (h : HasRay S 0 b) : False := by
  obtain ⟨x,y,k,kp,r⟩ := h
  have ⟨i,_,hit⟩ := Vertical.vertical_halts x y (k*b) 0
     (st.safe _ _ r.first).1 (Nat.mul_pos kp p)
  have q := r i
  rw [Nat.mul_zero,Nat.add_zero,Nat.mul_assoc i k b,Nat.mul_comm i (k*b)] at q
  exact (st.safe _ _ q).2.2 hit

theorem Stable.horizontal {S : Region} (st : Stable S) {N a : Nat}
    (bound : Narrow S N) (p : 0 < a) (h : HasRay S a 0) : False := by
  obtain ⟨x,y,k,kp,r⟩ := h
  have climb (t : Nat) : ∃ z w, t ≤ w ∧ Ray S z w a 0 k := by
    induction t with
    | zero => exact ⟨x,y,by omega,r⟩
    | succ t ih =>
      obtain ⟨z,w,le,l⟩ := ih
      have wp := (st.safe _ _ l.first).2.1
      have u := Nat.mul_le_mul_left (w+1) kp
      rw [Nat.mul_one] at u
      have m := Nat.mul_le_mul_left ((w+1)*k) p
      rw [Nat.mul_one] at m
      have g := l.shift (w+1)
      rw [Nat.mul_zero,Nat.add_zero] at g
      exact ⟨_,3*w,by omega,g.left st (by omega) (by omega)⟩
  obtain ⟨z,w,gt,l⟩ := climb (N+1)
  have ⟨_,_,_,_,_,b⟩ := bound.ray kp l
  have e := b p rfl
  omega

theorem Stable.diagonal {S : Region} (st : Stable S) {N a : Nat}
    (bound : Narrow S N) (p : 0 < a) (h : HasRay S a a) : False := by
  obtain ⟨x,y,k,kp,r⟩ := h
  rcases (st.safe _ _ r.first).guard with l|g
  · have v := r.left st l (by omega)
    rw [Nat.sub_self] at v
    exact st.vertical (by omega : 0 < 3*a) ⟨_,_,_,kp,v⟩
  · have v := r.right st g (by omega)
    rw [Nat.sub_self] at v
    exact st.horizontal bound (by omega : 0 < 3*a) ⟨_,_,_,kp,v⟩

-- Lower bound for the sum of the coordinates of any nonzero integer
-- representative of a direction. This avoids a primitive-pair convention.
def Height (a b L : Nat) := ∀ c d : Nat, 0 < c+d → a*d = b*c → L ≤ c+d

theorem Height.swap {a b L : Nat} (h : Height a b L) : Height b a L := by
  intro c d p e
  have t := h d c (by omega) e.symm
  omega

theorem Height.grow {a b L : Nat} (h : Height a b L) (bp : 0 < b)
    (ab : b < a) (ne : a%3 ≠ b%3) : Height (a-b) (3*b) (L+1) := by
  intro c d p eq
  have dp : 0 < d := by
    by_cases dz : d = 0
    · subst d
      have g := Nat.mul_pos (by omega : 0 < 3*b) (by omega : 0 < c)
      rw [Nat.mul_zero] at eq; omega
    omega
  have dv : d%3 = 0 := by
    have t : (a-b)*d%3 = 0 := by rw [eq,Nat.mul_assoc]; omega
    rw [Nat.mul_mod] at t
    have z : (a-b)%3 = 1 ∨ (a-b)%3 = 2 := by omega
    rcases z with z|z <;> rw [z] at t <;> omega
  let v := d/3
  have d3 : d = 3*v := by unfold v; omega
  have e : (a-b)*v = b*c := by
    rw [d3,Nat.mul_left_comm (a-b) 3 v,Nat.mul_assoc 3 b c] at eq
    exact Nat.mul_left_cancel (by omega) eq
  rw [Nat.sub_mul] at e
  have ge := Nat.mul_le_mul_right v (Nat.le_of_lt ab)
  have s := h (c+v) v (by omega) (by rw [Nat.mul_add]; omega)
  omega

theorem Stable.grow {S : Region} (st : Stable S) {N : Nat} (bound : Narrow S N)
    (t : Nat) (a b L : Nat) (p : 0 < a) (q : 0 < b)
    (r : HasRay S a b) (ne : a%3 ≠ b%3) (h : Height a b L) : L+t ≤ N := by
  induction t generalizing a b L with
  | zero =>
    obtain ⟨x,y,k,kp,g⟩ := r
    obtain ⟨c,d,pos,le,eq,_⟩ := bound.ray kp g
    have z := h c d pos eq
    omega
  | succ t ih =>
    by_cases gt : b < a
    · have u := ih (a-b) (3*b) (L+1) (by omega) (by omega)
          (r.left st gt) (by omega) (h.grow q gt ne)
      omega
    · have lt : a < b := by omega
      have u := ih (3*a) (b-a) (L+1) (by omega) (by omega)
          (r.right st lt) (by omega) (h.swap.grow p lt (Ne.symm ne)).swap
      omega

theorem Stable.noRay {S : Region} (st : Stable S) {N : Nat} (bound : Narrow S N)
    (limit a b : Nat) (upper : a+b ≤ limit) (ab : 0 < a+b)
    (r : HasRay S a b) : False := by
  induction limit generalizing a b with
  | zero => omega
  | succ limit ih =>
    by_cases az : a = 0
    · subst a; exact st.vertical (by omega) r
    by_cases bz : b = 0
    · subst b; exact st.horizontal bound (by omega) r
    by_cases diag : a = b
    · subst b; exact st.diagonal bound (by omega) r
    by_cases same : a%3 = b%3
    · by_cases gt : a > b
      · have h := r.left st gt
        rw [show a-b = 3*((a-b)/3) by omega] at h
        exact ih _ _ (by omega) (by omega) h.normal
      · have h := r.right st (by omega)
        rw [show b-a = 3*((b-a)/3) by omega] at h
        exact ih _ _ (by omega) (by omega) h.normal
    · have bad := st.grow bound N a b 1 (by omega) (by omega)
          r same (fun _ _ p _ => p)
      omega

theorem Stable.unbounded {S : Region} (st : Stable S) {x y : Nat} (s : S x y)
    (t : Nat) : ∃ u v, S u v ∧ t ≤ u+v := by
  induction t with
  | zero => exact ⟨x,y,s,by omega⟩
  | succ t ih =>
    obtain ⟨u,v,p,le⟩ := ih
    have safe := st.safe _ _ p
    have q := safe.2.1
    rcases safe.guard with l|r
    · exact ⟨_,_,st.left p l,by omega⟩
    · exact ⟨_,_,st.right p r,by omega⟩

theorem no_semilinear_invariant {S : Region} (h : Semi S) (st : Stable S) :
    ∀ x y, ¬ S x y := by
  intro x y s
  have ⟨N,bound⟩ := h.narrow st.safe
  rcases h.ray_or_bounded with ⟨a,b,p,r⟩|⟨K,b⟩
  · exact st.noRay bound (a+b) a b (by omega) p r
  · obtain ⟨u,v,uv,gt⟩ := st.unbounded s (K+1)
    have bad := b u v uv
    omega
end Ternary
#print axioms Ternary.no_semilinear_invariant

namespace Ternary
/-- Local certificate obligations, with no assumption of long-run safety. -/
structure Local (S : Region) : Prop where
  positive : ∀ {x y}, S x y → 0 < x ∧ 0 < y
  misses : ∀ {x y}, S x y → ¬(y = x ∨ y = x+1)
  left : ∀ {x y}, S x y → x > y → S (x-y) (3*y)
  right : ∀ {x y}, S x y → y > x+1 → S (3*x+1) (y-x)

theorem Local.sound {S : Region} (h : Local S) : Stable S := by
  refine ⟨?_, h.left, h.right⟩
  intro x y xy
  have ⟨p,q⟩ := h.positive xy
  refine ⟨p,q,?_⟩
  intro bad
  clear p q
  induction bad with
  | stop stop => exact h.misses xy stop
  | left gt _ ih => exact ih (h.left xy gt)
  | right gt _ ih => exact ih (h.right xy gt)

theorem no_local_certificate {S : Region} (sem : Semi S) (h : Local S) :
    ∀ x y, ¬ S x y := no_semilinear_invariant sem h.sound
end Ternary
#print axioms Ternary.no_local_certificate
