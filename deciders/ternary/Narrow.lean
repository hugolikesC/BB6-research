import Quadrant

namespace Ternary
abbrev Region := Nat → Nat → Prop

/-- Translation by (a,b) maps S into S. -/
def Period (S : Region) (a b : Nat) := ∀ x y, S x y → S (x+a) (y+b)

/-- A translate of an additive submonoid. Finite generation is unnecessary here. -/
def Piece (S : Region) : Prop :=
  ∃ x y, S x y ∧ ∀ z w, S z w →
    ∃ a b, z = x+a ∧ w = y+b ∧ Period S a b

/-- Includes all ordinary semilinear sets. -/
inductive Semi : Region → Prop
  | empty : Semi (fun _ _ => False)
  | piece {S} (lin : Piece S) : Semi S
  | union {S T} (l : Semi S) (r : Semi T) : Semi (fun x y => S x y ∨ T x y)

def AllSafe (S : Region) := ∀ x y, S x y → Safe x y

def Ray (S : Region) (x y a b k : Nat) :=
  ∀ i : Nat, S (x + i*k*a) (y + i*k*b)

def HasRay (S : Region) (a b : Nat) :=
  ∃ x y k, 0 < k ∧ Ray S x y a b k

def Narrow (S : Region) (N : Nat) :=
  ∀ x y, S x y → ∃ a b : Nat, 0 < a+b ∧ a+b ≤ N ∧
    x*b ≤ y*a+N ∧ y*a ≤ x*b+N

theorem Period.many {S : Region} {a b x y : Nat} (h : Period S a b)
    (xy : S x y) (i : Nat) : S (x+i*a) (y+i*b) := by
  induction i with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using xy
  | succ i ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact h _ _ ih

theorem Period.orient {S : Region} {x y a b c d : Nat} (p : Period S a b)
    (q : Period S c d) (xy : S x y) (safe : AllSafe S) :
    a*d = b*c := by
  have h : Grid x y a b c d := fun i j => safe _ _ (q.many (p.many xy i) j)
  exact h.dependent

theorem Semi.narrow {S : Region} (h : Semi S) (safe : AllSafe S) : ∃ N, Narrow S N := by
  induction h with
  | empty => exact ⟨0,fun _ _ e => False.elim e⟩
  | @piece S lin =>
    obtain ⟨x,y,xy,all⟩ := lin
    by_cases hp : ∃ a b : Nat, 0 < a+b ∧ Period S a b
    · obtain ⟨a,b,pos,p⟩ := hp
      refine ⟨a+b+x*b+y*a,?_⟩
      intro z w zw
      obtain ⟨c,d,rfl,rfl,q⟩ := all z w zw
      have e := p.orient q xy safe
      rw [Nat.mul_comm a d,Nat.mul_comm b c] at e
      refine ⟨a,b,pos,by omega,?_⟩
      rw [Nat.add_mul,Nat.add_mul]
      omega
    · refine ⟨y+1,?_⟩
      intro z w zw
      obtain ⟨c,d,rfl,rfl,q⟩ := all z w zw
      have z : ¬0<c+d := fun l => hp ⟨c,d,l,q⟩
      exact ⟨1,0,by omega,by omega,by omega,by omega⟩
  | union _ _ l r =>
    obtain ⟨a,h⟩ := l (fun x y s => safe x y (.inl s))
    obtain ⟨b,k⟩ := r (fun x y s => safe x y (.inr s))
    refine ⟨a+b,?_⟩
    intro x y xy
    cases xy with
    | inl s =>
      obtain ⟨u,v,p,ub,ab,ba⟩ := h x y s
      exact ⟨u,v,p,by omega,by omega,by omega⟩
    | inr s =>
      obtain ⟨u,v,p,ub,ab,ba⟩ := k x y s
      exact ⟨u,v,p,by omega,by omega,by omega⟩

theorem Semi.ray_or_bounded {S : Region} (h : Semi S) :
    (∃ a b, 0 < a+b ∧ HasRay S a b) ∨ (∃ N, ∀ x y, S x y → x+y ≤ N) := by
  induction h with
  | empty => exact .inr ⟨0,fun _ _ e => False.elim e⟩
  | @piece S lin =>
    obtain ⟨x,y,xy,all⟩ := lin
    by_cases hp : ∃ a b : Nat, 0 < a+b ∧ Period S a b
    · obtain ⟨a,b,pos,p⟩ := hp
      refine .inl ⟨a,b,pos,x,y,1,by omega,?_⟩
      intro i
      rw [Nat.mul_one]
      exact p.many xy i
    · refine .inr ⟨x+y,?_⟩
      intro z w zw
      obtain ⟨c,d,rfl,rfl,q⟩ := all z w zw
      have z : ¬0<c+d := fun l => hp ⟨c,d,l,q⟩
      omega
  | union _ _ l r =>
    rcases l with ⟨a,b,p,x,y,k,kp,f⟩|⟨u,hu⟩
    · exact .inl ⟨a,b,p,x,y,k,kp,fun i => .inl (f i)⟩
    rcases r with ⟨a,b,p,x,y,k,kp,f⟩|⟨v,hv⟩
    · exact .inl ⟨a,b,p,x,y,k,kp,fun i => .inr (f i)⟩
    refine .inr ⟨u+v,?_⟩
    intro x y hxy
    rcases hxy with hxy|hxy
    · have e := hu x y hxy; omega
    · have e := hv x y hxy; omega

theorem Narrow.ray {S : Region} {N x y a b k : Nat} (h : Narrow S N)
    (kp : 0 < k) (r : Ray S x y a b k) :
    ∃ c d, 0 < c+d ∧ c+d ≤ N ∧ a*d = b*c ∧ (0 < a → b=0 → y ≤ N) := by
  let j := x*N+y*N+N+1
  have jbig : x*N+y*N+N < j*k := by
    have e := Nat.mul_le_mul_left j kp
    rw [Nat.mul_one] at e
    unfold j at *
    omega
  have ⟨c,d,p,q,le,ge⟩ := h _ _ (r j)
  rw [Nat.add_mul x (j*k*a) d,Nat.add_mul y (j*k*b) c,Nat.mul_assoc (j*k) a d,Nat.mul_assoc (j*k) b c] at le ge
  have u := Nat.mul_le_mul_left x (by omega : d ≤ N)
  have v := Nat.mul_le_mul_left y (by omega : c ≤ N)
  have eq : a*d = b*c := by
    by_cases lt : a*d < b*c
    · have bad := Nat.mul_le_mul_left (j*k) lt
      rw [Nat.mul_succ] at bad; omega
    by_cases gt : b*c < a*d
    · have bad := Nat.mul_le_mul_left (j*k) gt
      rw [Nat.mul_succ] at bad; omega
    omega
  refine ⟨c,d,p,q,eq,?_⟩
  intro pos bz
  subst b
  rw [Nat.zero_mul] at eq
  have dz : d = 0 := (Nat.mul_eq_zero.mp eq).resolve_left (by omega)
  subst d
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at ge
  have l := Nat.mul_le_mul_left y (by omega : 1 ≤ c)
  rw [Nat.mul_one] at l
  omega

end Ternary
