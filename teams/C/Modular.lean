import Std
/- The modular engine for line 447. Unlike a mere period search, the statement
   here quantifies over every modulus. The list argument is adapted from
   ../../deciders/ternary/Vertical.lean. -/
namespace Late.Residues

private theorem exhaust {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (len : xs.length = ys.length) : ys ⊆ xs := by
  induction xs generalizing ys with
  | nil =>
    have e : ys = [] := List.length_eq_zero_iff.mp len.symm
    subst ys
    exact fun _ hx => hx
  | cons a l ih =>
    rcases List.nodup_cons.mp nd with ⟨ha,hnd⟩
    have ⟨u,v,eq⟩ := List.append_of_mem (sub (by simp : a ∈ a::l))
    subst ys
    have sub' : l ⊆ u ++ v := by
      intro x hx
      have h := sub (List.mem_cons.mpr (.inr hx))
      rw [List.mem_append,List.mem_cons] at h
      have ne : x ≠ a := by intro h; subst x; contradiction
      rw [List.mem_append]
      rcases h with h|h|h
      · exact .inl h
      · contradiction
      · exact .inr h
    have rev := ih hnd sub' (by simp at len ⊢; omega)
    intro x hx
    rw [List.mem_append,List.mem_cons] at hx
    rw [List.mem_cons]
    rcases hx with hx|hx|hx
    · exact .inr (rev (List.mem_append.mpr (.inl hx)))
    · exact .inl hx
    · exact .inr (rev (List.mem_append.mpr (.inr hx)))

private theorem mulEq {a b M : Nat} (h : a % M = b % M) (c : Nat) :
    (a*c) % M = (b*c) % M := by rw [Nat.mul_mod,h,← Nat.mul_mod]

theorem period (b M : Nat) (big : M > 1) :
    ∃ i L, 0 < L ∧ L < M ∧ b^i % M = b^(i+L) % M := by
  by_cases hz : ∃ i, b^i % M = 0
  · obtain ⟨i,hi⟩ := hz
    exact ⟨i,1,by omega,big,by rw [Nat.pow_succ,Nat.mul_mod,hi]; simp⟩
  apply Classical.byContradiction
  intro none
  let xs := (List.range M).map (fun n => b^n % M)
  have len : xs.length = (List.range M).length := by simp [xs]
  have sub : xs ⊆ List.range M := by
    intro a ha
    obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (hu ▸ Nat.mod_lt _ (by omega : M > 0))
  have nd : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    simp [xs] at eq
    rw [len,List.length_range] at hi hj
    exact none ⟨i,j-i,by omega,by omega,by rw [Nat.add_sub_of_le (by omega : i ≤ j)]; exact eq⟩
  have hzero : 0 ∈ xs := exhaust nd sub len (by simp; omega)
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hzero
  exact hz ⟨i,hi⟩

private theorem advance {b i L M : Nat} (h : b^i % M = b^(i+L) % M)
    (n : Nat) (hi : i ≤ n) (k : Nat) : b^n % M = b^(n+k*L) % M := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine ih.trans ?_
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show i ≤ n+k*L by omega)
    rw [hu,show i+u+L = i+L+u by omega,Nat.pow_add,Nat.pow_add b (i+L)]
    exact mulEq h (b^u)

private theorem align (x y L M : Nat) (hm : M > 0) (e : x % L = y % L) :
    ∃ k, (x+k*L) % M = y % M := by
  let u := x/L
  let v := y/L
  have hx : x % L + u*L = x := by rw [Nat.mul_comm]; exact Nat.mod_add_div x L
  have hy : y % L + v*L = y := by rw [Nat.mul_comm]; exact Nat.mod_add_div y L
  have hu : (M-1)*(u*L)+u*L = M*(u*L) := by
    rw [← Nat.succ_mul, show (M-1).succ = M by omega]
  refine ⟨v+(M-1)*u,?_⟩
  have id : x+(v+(M-1)*u)*L = y+M*(u*L) := by
    rw [Nat.add_mul, Nat.mul_assoc (M-1)]
    omega
  rw [id,Nat.add_mul_mod_self_left]

theorem all_moduli (b c h M : Nat) (hm : 0 < M) (N : Nat) :
    ∃ t, N ≤ t ∧ (t+h)%M = (b^t*c)%M := by
  induction M using Nat.strongRecOn generalizing N with
  | ind M ih =>
    by_cases small : M = 1
    · subst M; exact ⟨N,by omega,by omega⟩
    obtain ⟨i,L,hL,lt,hp⟩ := period b M (by omega)
    obtain ⟨n,hn,e⟩ := ih L lt hL (max N i)
    obtain ⟨k,hk⟩ := align (n+h) (b^n*c) L M hm e
    refine ⟨n+k*L,by omega,?_⟩
    rw [show n+k*L+h = n+h+k*L by omega,hk]
    exact mulEq (advance hp n (by omega) k) c

theorem right447 (a S M N : Nat) (hm : 0 < M) :
    ∃ t, N ≤ t ∧ (S+t+8)%M = (2^(t+1)*(a+5))%M := by
  obtain ⟨t,ht,h⟩ := all_moduli 2 (2*(a+5)) (S+8) M hm N
  exact ⟨t,ht,by rw [Nat.pow_succ,Nat.mul_assoc,show S+t+8=t+(S+8) by omega]; exact h⟩

#print axioms right447
end Late.Residues

/- For 32 the X coordinate on repeated R returns obeys X' = 4X + 4.
   Use 3(2X_t + 1) + 5 = (6X+8)4^t to avoid division by three. -/
namespace Late.Residues

private theorem balance {x y a b M : Nat} (e : x + M*a = y + M*b) :
    x%M = y%M := by
  have h := congrArg (· % M) e
  change (x+M*a)%M=(y+M*b)%M at h
  rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at h

private theorem addRight {x y M : Nat} (e : x%M=y%M) (a : Nat) :
    (x+a)%M=(y+a)%M := by rw [Nat.add_mod,e,←Nat.add_mod]

private theorem cancelRight {x y M a : Nat} (hm : 0 < M)
    (e : (x+a)%M=(y+a)%M) : x%M=y%M := by
  have h := addRight e ((M-1)*a)
  have hx : a+(M-1)*a=M*a := by
    rw [Nat.add_comm,←Nat.succ_mul,show (M-1).succ=M by omega]
  rwa [Nat.add_assoc,Nat.add_assoc,hx,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_left] at h

private theorem inv3 (u : Nat) (hu : u % 3 ≠ 0) (s : Nat) :
    ∃ v, (3^s*v)%u=1%u := by
  have ⟨r,hr⟩ : ∃ r, (3*r)%u=1%u := by
    by_cases h : u%3 = 1
    · refine ⟨(2*u+1)/3, ?_⟩
      rw [show 3*((2*u+1)/3) = 1+2*u by omega, Nat.add_mul_mod_self_right]
    · refine ⟨(u+1)/3, ?_⟩
      rw [show 3*((u+1)/3) = 1+1*u by omega, Nat.add_mul_mod_self_right]
  induction s with
  | zero => exact ⟨1,by simp⟩
  | succ s ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v*r,?_⟩
    rw [Nat.pow_succ,show 3^s*3*(v*r)=(3^s*v)*(3*r) by ac_rfl]
    rw [mulEq hv,Nat.one_mul,hr]

private theorem mulCancel {x y u c v : Nat} (hv : (c*v)%u=1%u)
    (h : (c*x)%u=(c*y)%u) : x%u=y%u := by
  have h' := mulEq h v
  rwa [show c*x*v=c*v*x by ac_rfl,show c*y*v=c*v*y by ac_rfl,
    mulEq hv,mulEq hv,Nat.one_mul,Nat.one_mul] at h'

private theorem combine {x y p u v : Nat} (hu : 0 < u) (hv : (p*v)%u=1%u)
    (hp : x%p=y%p) (hs : x%u=y%u) : x%(p*u)=y%(p*u) := by
  have e : (p*(x/p)+x%p)%u=(p*(y/p)+x%p)%u := by
    rw [Nat.div_add_mod,hs, hp,Nat.div_add_mod]
  have ht := mulCancel hv (cancelRight hu e)
  rw [Nat.mod_mul,Nat.mod_mul,hp,ht]

private theorem factor3 (m : Nat) (hm : m > 0) :
    ∃ s u, m = 3^s*u ∧ u%3 ≠ 0 ∧ 0 < u := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m%3 = 0
    · obtain ⟨s,u,eq,hu,hp⟩ := ih (m/3) (by omega) (by omega)
      refine ⟨s+1,u,?_,hu,hp⟩
      rw [Nat.pow_succ,Nat.mul_comm (3^s),Nat.mul_assoc,←eq]
      omega
    · exact ⟨0,m,by simp,h,hm⟩

private theorem cube (d w : Nat) :
    (1+3*d*(1+3*w))^3 =
    1+3*(d*3)*(1+3*(w+d*(1+3*w)^2+d*d*(1+3*w)^3)) := by
  generalize h : 1+3*w = v
  have e : (1+3*d*v)^3 =
      1+3*(d*3)*(v+3*(d*v^2+d*d*v^3)) := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.mul_add,
      Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    simp only [←Nat.mul_assoc]
    omega
  rw [e,show v+3*(d*v^2+d*d*v^3) = 1+3*(w+d*v^2+d*d*v^3) by omega]

private theorem powFour (s : Nat) :
    ∃ w, 4^(3^s) = 1+3*(3^s)*(1+3*w) := by
  induction s with
  | zero => exact ⟨0,by decide⟩
  | succ s ih =>
    obtain ⟨w,hw⟩ := ih
    rw [Nat.pow_succ,Nat.pow_mul,hw,cube]
    exact ⟨_,rfl⟩

private def linear (S t : Nat) := 9*t+(3*S+5)
private def expo (X t : Nat) := 4^t*(6*X+8)

private theorem expoForm (X t : Nat) : ∃ z, expo X t=2+3*z := by
  induction t with
  | zero => exact ⟨2*X+2, by simp [expo]; omega⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨4*z+2,?_⟩
    rw [show expo X (t+1) = 4 * expo X t by
      simp only [expo,Nat.pow_succ]; ac_rfl,hz]
    omega

private theorem liftExpo (X t s k : Nat) :
    ∃ z, expo X (t+3^s*k) = expo X t + 3*(3^s)*(2*k+3*z) := by
  obtain ⟨w,hw⟩ := powFour s
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    let t' := t+3^s*k
    obtain ⟨v,hv⟩ := expoForm X t'
    refine ⟨z+v+expo X t'*w,?_⟩
    have he : expo X (t'+3^s) = expo X t' + 3*(3^s)*(expo X t'*(1+3*w)) := by
      simp only [expo, Nat.pow_add,hw,Nat.mul_add, Nat.add_mul,Nat.mul_one]
      ac_rfl
    have hc : 2*k+3*z+expo X t'*(1+3*w) =
        2*(k+1)+3*(z+v+expo X t'*w) := by
      rw [Nat.mul_add, Nat.mul_one, show expo X t'*(3*w)=3*(expo X t'*w) by ac_rfl]
      omega
    rw [Nat.mul_succ,←Nat.add_assoc]
    change expo X (t'+3^s) = _
    rw [he,←hc,Nat.mul_add (3*3^s),←Nat.add_assoc,←hz]

/- Lift the target from 3d to 9d. If F(t)+3da=G(t)+3db,
   replacing t by t+d(a+2b) makes the new discrepancy a multiple of 9d. -/
private theorem pure3 (X S s : Nat) :
    ∃ t a b, linear S t + (3*3^s)*a = expo X t + (3*3^s)*b := by
  induction s with
  | zero =>
    exact ⟨0,2*X+1,S,by simp [linear,expo]; omega⟩
  | succ s ih =>
    obtain ⟨t,a,b,h⟩ := ih
    obtain ⟨z,hz⟩ := liftExpo X t s (a+2*b)
    refine ⟨t+3^s*(a+2*b),z,b,?_⟩
    rw [hz,Nat.pow_succ]
    unfold linear at h ⊢
    generalize hds : 3^s = d at h ⊢
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at h ⊢
    simp only [←Nat.mul_assoc] at h ⊢
    omega


private theorem affine_mod (b c r h u N : Nat) (hu : u>0)
    (inv : ∃ v, (c*v)%u=1%u) :
    ∃ k, N ≤ k ∧ (c*k+h)%u=(b^k*r)%u := by
  obtain ⟨v,hv⟩ := inv
  obtain ⟨k,hn,he⟩ := all_moduli b (r*v) (h*v) u hu N
  refine ⟨k,hn,?_⟩
  apply mulCancel (x:=c*k+h) (y:=b^k*r) (u:=u) (c:=v) (v:=c)
    (by rw [Nat.mul_comm]; exact hv)
  have hc : (v*(c*k)) % u = k%u := by
    rw [show v*(c*k) = (c*v)*k by ac_rfl,mulEq hv,Nat.one_mul]
  rw [Nat.mul_add,Nat.add_mod,hc,Nat.mul_comm v h,←Nat.add_mod,he]
  congr 1
  ac_rfl

/-- X after t applications of the unguarded R affine rule of line 32. -/
def rightX (X : Nat) : Nat → Nat
  | 0 => X
  | t+1 => 4 * rightX X t + 4

private theorem expoRight (X t : Nat) :
    expo X t = 3*(2*rightX X t+1)+5 := by
  induction t with
  | zero => simp [expo,rightX]; omega
  | succ t ih =>
    rw [show expo X (t+1)=4*expo X t by
          simp only [expo,Nat.pow_succ]; ac_rfl,ih,rightX]
    omega

theorem right32 (X S M N : Nat) (hm : 0 < M) :
    ∃ t, N ≤ t ∧ (S+3*t)%M=(2*rightX X t+1)%M := by
  obtain ⟨s,u,eq,hu,hp⟩ := factor3 M hm
  obtain ⟨t,a,b,h⟩ := pure3 X S s
  have inv : ∃ v, ((9*3^s)*v)%u=1%u := by
    rw [show 9*3^s=3^(s+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact inv3 u hu _
  obtain ⟨k,hn,he⟩ := affine_mod (4^(3^s)) (9*3^s) (expo X t) (linear S t) u N hp inv
  have ht : (linear S (t+3^s*k))%u = (expo X (t+3^s*k))%u := by
    rw [show linear S (t+3^s*k)=9*3^s*k+linear S t by
         simp only [linear,Nat.mul_add,Nat.mul_assoc]; ac_rfl,
        show expo X (t+3^s*k)=(4^(3^s))^k * expo X t by
         simp only [expo,Nat.pow_add,Nat.pow_mul]; ac_rfl]
    exact he
  have hl : (linear S (t+3^s*k))%(3*3^s) = (expo X (t+3^s*k))%(3*3^s) := by
    obtain ⟨z,hz⟩ := liftExpo X t s k
    have lin : linear S (t+3^s*k) = linear S t + (3*3^s)*(3*k) := by
      generalize 3^s = d
      simp only [linear,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      simp only [←Nat.mul_assoc]
      omega
    rw [lin,hz,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
    exact balance h
  obtain ⟨v,hv⟩ := inv3 u hu (s+1)
  rw [Nat.pow_succ,Nat.mul_comm (3^s) 3] at hv
  have combined := combine hp hv hl ht
  have e : 0 < 3^s := Nat.pow_pos (by decide)
  have hh : k ≤ 3^s*k := by
    simpa using Nat.mul_le_mul_right k (show 1 ≤ 3^s from e)
  refine ⟨t+3^s*k,by omega,?_⟩
  rw [Nat.mul_assoc 3 (3^s) u,←eq,expoRight,
    show linear S (t+3^s*k)=3*(S+3*(t+3^s*k))+5 by unfold linear; omega] at combined
  have hh' := cancelRight (show 0 < 3*M by omega) combined
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at hh'
  exact Nat.mul_left_cancel (by decide : 0<3) hh'

#print axioms right32
end Late.Residues
