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
