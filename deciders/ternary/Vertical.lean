import Pair
/-
  A residue completeness result for the unguarded formula B.
  The method uses cycles of the first coordinate and a descending modulus.
  Lean 4 core only.
-/
namespace Ternary.Vertical

def first (m : Nat) : Nat → Nat
  | 0 => m
  | i+1 => 3 * first m i + 1

-- The increase in (first coordinate minus second coordinate).
def inc (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => inc m i + first m (i+1)

theorem telescoping (m n : Nat) :
    2 * inc m n + n + 3*m = 3 * first m n := by
  induction n with
  | zero => simp [inc,first]
  | succ n ih => rw [inc, first]; omega

theorem addEq {a b c d M : Nat} (h : a % M = b % M) (k : c % M = d % M) :
    (a+c) % M = (b+d) % M := by
  rw [Nat.add_mod, h, k, ← Nat.add_mod]

theorem mulEq {a b M : Nat} (h : a % M = b % M) (c : Nat) :
    (c*a) % M = (c*b) % M := by
  rw [Nat.mul_mod,h,← Nat.mul_mod]

theorem cancel {a b c M : Nat} (hp : 0 < M) (h : (a+c) % M = (b+c) % M) :
    a % M = b % M := by
  have aux (n : Nat) : (n+c+(M-c%M))%M = n%M := by
    rw [Nat.add_assoc, ← Nat.add_mod_mod, ← Nat.mod_add_mod c M (M-c%M), Nat.add_mod_mod]
    rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ hp)), Nat.add_mod_right]
  rw [← aux a, ← aux b]
  exact addEq h rfl

theorem sum_append (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a l ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,Nat.add_assoc]

theorem cover {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (len : xs.length = ys.length) : ys ⊆ xs ∧ xs.sum = ys.sum := by
  induction xs generalizing ys with
  | nil =>
    have e : ys = [] := List.length_eq_zero_iff.mp len.symm
    subst ys; exact ⟨fun _ h => h,rfl⟩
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
    have ⟨rev,seq⟩ := ih hnd sub' (by simp at len ⊢; omega)
    constructor
    · intro x hx
      rw [List.mem_append,List.mem_cons] at hx
      rw [List.mem_cons]
      rcases hx with h|h|h
      · exact .inr (rev (List.mem_append.mpr (.inl h)))
      · exact .inl h
      · exact .inr (rev (List.mem_append.mpr (.inr h)))
    · rw [List.sum_cons,seq,sum_append,sum_append,List.sum_cons]
      omega

theorem sum_range (M : Nat) : 2 * (List.range M).sum + M = M*M := by
  induction M with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,sum_append,List.sum_cons,List.sum_nil,Nat.succ_mul i (i+1),Nat.mul_succ i i]
    omega

theorem sum_classes (m M k : Nat) :
    ((List.range k).map (fun i => first m (i+1) % M)).sum % M = inc m k % M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.map_append,sum_append,inc]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact addEq ih (Nat.mod_mod _ _)

theorem next_class {m i j M : Nat} (h : first m i % M = first m j % M) :
    first m (i+1) % M = first m (j+1) % M := by
  rw [first, first]
  exact addEq (mulEq h 3) rfl

-- In at least one return of the first residue the difference has advanced.
theorem nonzero_return (m M : Nat) (big : 1 < M) :
    ∃ i j, i < j ∧ first m i % M = first m j % M ∧ inc m i % M ≠ inc m j % M := by
  have mp : 0 < M := by omega
  apply Classical.byContradiction
  intro no
  have same : ∀ i j, first m i % M = first m j % M → inc m i % M = inc m j % M := by
    intro i j h
    by_cases eq : i = j
    · subst j; rfl
    apply Classical.byContradiction; intro neq
    by_cases lt : i < j
    · exact no ⟨i,j,lt,h,neq⟩
    · exact no ⟨j,i,by omega,h.symm,Ne.symm neq⟩
  have determine : ∀ i j, first m i % M = first m j % M → i % M = j % M := by
    intro i j h
    have e := mulEq h 3
    rw [← telescoping, ← telescoping] at e
    have z := cancel mp e
    rw [Nat.add_comm (2 * inc m i),Nat.add_comm (2 * inc m j)] at z
    exact cancel mp (z.trans (addEq rfl (mulEq (same i j h).symm 2)))
  let f := fun i => first m (i+1) % M
  let xs := (List.range M).map f
  have len : xs.length = (List.range M).length := by simp [xs]
  have nd : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij h
    simp [xs,f] at h
    have eq := cancel mp (determine _ _ h)
    rw [len,List.length_range] at hi hj
    rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at eq
    omega
  have sub : xs ⊆ List.range M := by
    intro x hx
    have ⟨i,_,eq⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (eq ▸ (Nat.mod_lt (first m (i+1)) mp))
  have ⟨allres,sum⟩ := cover nd sub len
  have every (x : Nat) (h : x < M) : ∃ i, i < M ∧ first m (i+1) % M = x := by
    have ⟨i,hi,eq⟩ := List.mem_map.mp (allres (List.mem_range.mpr h))
    exact ⟨i,List.mem_range.mp hi,eq⟩
  have ⟨i,hi,h0⟩ := every _ (Nat.mod_lt (first m 0) mp)
  have ii : i+1 = M := by
    have z := determine _ _ h0
    by_cases h : i+1 < M
    · rw [Nat.mod_eq_of_lt h,Nat.zero_mod] at z; omega
    · omega
  have st := same _ _ h0
  rw [ii,inc,Nat.zero_mod,← sum_classes] at st
  change xs.sum % M = 0 at st
  rw [sum] at st
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero st
  have id := sum_range M
  rw [hk, Nat.mul_left_comm 2 M k, ← Nat.mul_succ] at id
  have odd : 2*k+1 = M := Nat.mul_left_cancel mp id
  have ⟨j,_,hj⟩ := every k (by omega)
  have ret : first m (j+1+1) % M = first m (j+1) % M := by
    rw [first,hj]
    have e := addEq (mulEq (hj.trans (Nat.mod_eq_of_lt (by omega : k < M)).symm) 3) (rfl : 1%M=1%M)
    rw [e, show 3*k+1 = k+M by omega, Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : k < M)]
  have bad := determine _ _ ret
  rw [Nat.add_comm (j+1) 1] at bad
  have h := cancel (a:=1) (b:=0) (c:=j+1) mp (by rw [Nat.zero_add]; exact bad)
  rw [Nat.mod_eq_of_lt big,Nat.zero_mod] at h
  contradiction

theorem period {m i j M g : Nat} (base : first m i % M = first m j % M)
    (shift : inc m j % M = (inc m i + g) % M) (k : Nat) :
    first m (i+k) % M = first m (j+k) % M ∧
    inc m (j+k) % M = (inc m (i+k) + g) % M := by
  induction k with
  | zero => exact ⟨base,shift⟩
  | succ k ih =>
    have h := next_class ih.1
    refine ⟨h,?_⟩
    rw [Nat.add_succ j, Nat.add_succ i, inc, inc]
    rw [Nat.add_right_comm (inc m (i+k)) _ g]
    exact addEq ih.2 h.symm

theorem slide_inc {m i j M g : Nat} (base : first m i % M = first m j % M)
    (shift : inc m j % M = (inc m i + g) % M) (t : Nat) (ti : i ≤ t)
    (ij : i ≤ j) (k : Nat) :
    inc m (t + k*(j-i)) % M = (inc m t + k*g) % M := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (period base shift (t+k*(j-i)-i)).2
    rw [show i+(t+k*(j-i)-i) = t+k*(j-i) by omega,
        show j+(t+k*(j-i)-i) = t+(k+1)*(j-i) by rw [Nat.succ_mul]; omega] at h
    rw [h, Nat.succ_mul k g, ← Nat.add_assoc]
    exact addEq ih rfl

theorem adjust {a b g M : Nat} (p : 0 < M) (h : a % g = b % g) :
    ∃ k, (a + k*g) % M = b % M := by
  have u := Nat.mod_add_div a g
  have v := Nat.mod_add_div b g
  rw [h] at u
  refine ⟨b/g + (M-1)*(a/g), ?_⟩
  have eq : a + (b/g + (M-1)*(a/g))*g = b + M*(g*(a/g)) := by
    rw [Nat.add_mul, Nat.mul_assoc (M-1), Nat.mul_comm (a/g) g,
        Nat.mul_comm (b/g) g, Nat.sub_mul, Nat.one_mul]
    have hh := Nat.mul_le_mul_right (g*(a/g)) p
    rw [Nat.one_mul] at hh
    omega
  rw [eq, Nat.add_mul_mod_self_left]

theorem vertical (m b lo M : Nat) (pos : 0 < M) :
    ∃ k, lo ≤ k ∧ inc m k % M = b % M := by
  induction M using Nat.strongRecOn generalizing lo with
  | ind M ih =>
    by_cases small : M = 1
    · exact ⟨lo, Nat.le_refl _,by simp [small,Nat.mod_one]⟩
    have ⟨i,j,ij,base,neq⟩ := nonzero_return m M (by omega)
    let g := (inc m j + (M - inc m i % M)) % M
    have shift : inc m j % M = (inc m i + g) % M := by
      unfold g
      rw [Nat.add_mod_mod,Nat.add_comm (inc m j), ← Nat.add_assoc]
      rw [← Nat.mod_add_mod (inc m i + _) M _, ← Nat.mod_add_mod (inc m i) M _]
      rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt _ pos)),Nat.mod_add_mod,
          Nat.add_mod_left]
    have gp : 0 < g := by
      by_cases h : g = 0
      · rw [h,Nat.add_zero] at shift
        exact False.elim (neq shift.symm)
      · omega
    have gs : g < M := Nat.mod_lt _ pos
    have ⟨t,tl,te⟩ := ih g gs (lo+i) gp
    have ⟨k,hk⟩ := adjust pos te
    refine ⟨t+k*(j-i),by omega,?_⟩
    exact (slide_inc base shift t (by omega) (by omega) k).trans hk

-- B^k sends (m,n) to (first m k, n - drain m k), in integer arithmetic.
def drain (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => drain m i + first m i

theorem inc_drain (m k : Nat) : inc m k + m = first m k + drain m k := by
  induction k with
  | zero => simp [inc,first,drain]
  | succ k ih => rw [inc,drain]; omega

theorem residue (m n lo M : Nat) (pos : 0 < M) :
    ∃ k, lo ≤ k ∧ (first m k + drain m k) % M = n % M := by
  have ⟨k,kl,hk⟩ := vertical m (n+(M-m%M)) lo M pos
  refine ⟨k,kl,?_⟩
  rw [← inc_drain, ← Nat.mod_add_mod, hk, Nat.mod_add_mod]
  rw [Nat.add_assoc,← Nat.add_mod_mod,← Nat.add_mod_mod (M-m%M) m, Nat.add_mod_mod]
  rw [Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ pos)),Nat.add_mod_right]

theorem first_lower (m k : Nat) : m + k ≤ first m k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [first]; omega

theorem first_shift (m k : Nat) : first m (k+1) = first (3*m+1) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [first,ih]; rfl

theorem drain_shift (m k : Nat) : drain m (k+1) = m + drain (3*m+1) k := by
  induction k with
  | zero => simp [drain,first]
  | succ k ih =>
    rw [drain,ih,first_shift,Nat.add_assoc]
    rfl

theorem diagonal_preimage (m k : Nat) (p : 0 < m) :
    ReachesDiagonal m (first m k + drain m k) := by
  induction k generalizing m with
  | zero => exact .stop (.inl rfl)
  | succ k ih =>
    rw [first_shift,drain_shift]
    have h := first_lower (3*m+1) k
    apply ReachesDiagonal.right (by omega)
    rw [show first (3*m+1) k + (m + drain (3*m+1) k) - m =
           first (3*m+1) k + drain (3*m+1) k by omega]
    exact ih _ (by omega)

-- Every tail of every positive vertical progression contains a halter.
theorem vertical_halts (m n M lo : Nat) (p : 0 < m) (q : 0 < M) :
    ∃ j, lo ≤ j ∧ ReachesDiagonal m (n+M*j) := by
  have ⟨k,kl,hk⟩ := residue m n (n+M*lo) M q
  let z := first m k + drain m k
  have a := first_lower m k
  have le : n+M*lo ≤ z := by unfold z; omega
  have eq : z = n + M * (z/M - n/M) := by
    have h := Nat.mod_add_div z M
    change z % M = n % M at hk
    rw [hk] at h
    have u := Nat.mod_add_div n M
    rw [Nat.mul_sub]
    omega
  have hl : lo ≤ z/M - n/M := by
    exact Nat.le_of_mul_le_mul_left (by omega : M*lo ≤ M*(z/M-n/M)) q
  refine ⟨z/M - n/M, hl, ?_⟩
  rw [← eq]
  exact diagonal_preimage m k p

end Ternary.Vertical
#print axioms Ternary.Vertical.vertical_halts
