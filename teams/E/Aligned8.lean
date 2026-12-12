import Seed8

/-!
A direct finite obstruction to using two words for the first five
aligned blocks, proved by comparing integer quotients. No external
Diophantine or asymptotic result is used.
-/

namespace Antihydra.TeamE

theorem lift_state (i j n u : Nat) (h : x j = x i + 2^n*u) :
    x (j+n) = x (i+n) + 3^n*u := by
  induction n generalizing i j u with
  | zero => simpa using h
  | succ n ih =>
    have hp : aligned false i j (2*(2^n*u)) := by
      simp only [aligned, Bool.false_eq_true, if_false]
      rw [Nat.pow_succ, Nat.mul_right_comm (2^n) 2 u, Nat.mul_comm _ 2] at h
      exact h
    have hn := next_pair false i j (2^n*u) hp
    simp only [aligned, Bool.false_eq_true, if_false] at hn
    rw [Nat.mul_left_comm 3 (2^n)] at hn
    have ht := ih (i+1) (j+1) (3*u) hn
    rw [Nat.add_right_comm i 1, Nat.add_right_comm j 1] at ht
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact ht

theorem quotient {a b N : Nat} (hle : a ≤ b) (he : a % N = b % N) :
    ∃ u, b = a + N*u := by
  have ha := Nat.mod_add_div a N
  have hb := Nat.mod_add_div b N
  refine ⟨b/N - a/N, ?_⟩
  rw [Nat.mul_sub]
  omega

theorem match_mod {i j : Nat} (n : Nat) (hij : i < j) :
    bitMatch false i j n ↔ x i % 2^n = x j % 2^n := by
  have h := grows hij
  have hp : aligned false i j (x j-x i) := by
    simp [aligned]; omega
  rw [residue_test false i j n _ hp]
  constructor
  · rintro ⟨u,hu⟩
    have hu' : x j = x i + 2^n*u := by omega
    rw [hu', Nat.add_mul_mod_self_left]
  · intro he
    obtain ⟨u,hu⟩ := quotient (Nat.le_of_lt h) he
    exact ⟨u,by omega⟩

theorem cancel_power {n m u : Nat} (h : 2^n ∣ 3^m*u) : 2^n ∣ u := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm (3^m) 3 u, Nat.mul_comm _ 3] at h
    exact ih ((cancel_three n _).mp h)

theorem compare_powers {a b : Nat} (h : a^13*8 ≤ b^13) (hle : a ≤ b)
    {n : Nat} (hn : 13 ≤ n) : a^n*8 ≤ b^n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [hk, Nat.pow_add, Nat.pow_add, Nat.mul_right_comm _ _ 8]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hle k)

theorem third_bound {n : Nat} (hn : 13 ≤ n) :
    x (3*n) ≤ 2^n*2^n := by
  have h2 : 27^n*8 ≤ 32^n := compare_powers (by decide) (by decide) hn
  apply Nat.le_of_mul_le_mul_left (c := 2^(3*n)) _ (Nat.pow_pos (by decide))
  have ht := telescoping (3*n)
  rw [Nat.pow_mul 3, Nat.pow_mul 2] at ht
  rw [Nat.pow_mul 2 3, ← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.le_trans (Nat.le_of_add_right_le (Nat.le_of_eq ht)) h2

theorem grow_twice (i n : Nat) :
    2^n*(x i - 1) + 1 ≤ x (i+2*n) := by
  induction n with
  | zero =>
    have hp := x_bound i
    simp only [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.one_mul]
    omega
  | succ n ih =>
    rw [show i+2*(n+1) = (i+2*n)+1+1 by omega, x, H, x, H,
      Nat.pow_succ, Nat.mul_right_comm _ 2 _]
    omega

theorem weak_grows {i j : Nat} (h : i ≤ j) : x i ≤ x j := by
  by_cases he : i = j
  · subst i; exact Nat.le_refl _
  · exact Nat.le_of_lt (grows (by omega))

theorem successor_diff {n i j : Nat} (hij : i < j)
    (hj : x j ≤ 2^n*2^n) (he : x i % 2^n = x j % 2^n) :
    x (i+n) % 2^n ≠ x (j+n) % 2^n := by
  intro h
  have hlt := grows hij
  obtain ⟨u,hu⟩ := quotient (Nat.le_of_lt hlt) he
  have hsu := lift_state i j n u hu
  obtain ⟨v,hv⟩ := quotient (weak_grows (by omega)) h
  have hd : 2^n ∣ 3^n*u := ⟨v, by omega⟩
  have up : 0 < u := by
    by_cases h0 : u = 0
    · rw [h0, Nat.mul_zero] at hu; omega
    · omega
  have hh := Nat.mul_le_mul_left (2^n) (Nat.le_of_dvd up (cancel_power hd))
  have hi := x_bound i
  omega

-- The following argument works at any offset meeting the size bound.
private def X (t i : Nat) : Nat := x (t+i)

private theorem monoX (t : Nat) {i j : Nat} (h : i ≤ j) : X t i ≤ X t j :=
  weak_grows (Nat.add_le_add_left h t)

private theorem strictX (t : Nat) {i j : Nat} (h : i < j) : X t i < X t j :=
  grows (Nat.add_lt_add_left h t)

private theorem liftX (t i j n u : Nat) (h : X t j = X t i + 2^n*u) :
    X t (j+n) = X t (i+n) + 3^n*u := by
  unfold X
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact lift_state _ _ _ _ h

private theorem successorX (t : Nat) {n i j : Nat} (hij : i < j)
    (hj : X t j ≤ 2^n*2^n) (he : X t i % 2^n = X t j % 2^n) :
    X t (i+n) % 2^n ≠ X t (j+n) % 2^n := by
  unfold X
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact successor_diff (Nat.add_lt_add_left hij t) hj he

private theorem first_bound {n t : Nat} (hs : X t (3*n) ≤ 2^n*2^n) :
    X t n ≤ 2^n := by
  have h := grow_twice (t+n) n
  rw [show t+n+2*n=t+3*n by omega] at h
  unfold X at *
  have hp : x (t+n) - 1 < 2^n := Nat.lt_of_mul_lt_mul_left (a := 2^n) (by omega)
  omega

-- If the two repeated starts have the same signed difference between
-- successor residues, their two quotients differ by a multiple of 2^n.
private theorem last_case (t : Nat) {n i : Nat} (hn : 0 < n) (hi : i < 2*n)
    (hs : X t (3*n) ≤ 2^n*2^n)
    (h2 : X t i % 2^n = X t (2*n) % 2^n)
    (h3 : X t 0 % 2^n = X t (3*n) % 2^n)
    (h1 : X t n % 2^n = X t (i+n) % 2^n)
    (h4 : X t (3*n) % 2^n = X t (4*n) % 2^n) : False := by
  obtain ⟨u,hu⟩ := quotient (monoX t (by omega)) h2
  obtain ⟨v,hv⟩ := quotient (monoX t (by omega)) h3
  obtain ⟨p,hp⟩ := quotient (monoX t (by omega)) h1
  obtain ⟨q,hq⟩ := quotient (monoX t (by omega)) h4
  have hsu := liftX t _ _ _ _ hu
  have hsv := liftX t _ _ _ _ hv
  rw [show 2*n+n=3*n by omega] at hsu
  rw [show 3*n+n=4*n by omega, Nat.zero_add] at hsv
  have hlt : X t (2*n) < X t (3*n) := strictX t (by omega)
  have hlo : X t 0 ≤ X t i := monoX t (by omega)
  have hvu : u < v := Nat.lt_of_mul_lt_mul_left (a := 2^n) (by omega)
  have hd : 2^n ∣ 3^n*(v-u) := by
    refine ⟨p+q, ?_⟩
    rw [Nat.mul_add, Nat.mul_sub]
    omega
  have hh := Nat.mul_le_mul_left (2^n)
    (Nat.le_of_dvd (show 0 < v-u by omega) (cancel_power hd))
  rw [Nat.mul_sub] at hh
  have h0 : 8 ≤ X t 0 := x_bound _
  omega

def key (t n j : Nat) := X t (j*n) % 2^n

def triple (t n a b c : Nat) : Prop :=
  a < b ∧ b < c ∧ c < 5 ∧
  key t n a ≠ key t n b ∧ key t n a ≠ key t n c ∧ key t n b ≠ key t n c

private theorem large_triple (t n : Nat) (hn : 0 < n)
    (hs3 : X t (3*n) ≤ 2^n*2^n) :
    triple t n 0 1 2 ∨ triple t n 0 1 3 ∨ triple t n 0 1 4 := by
  have hs1 := first_bound hs3
  have h01 : X t 0 % 2^n ≠ X t n % 2^n := by
    intro e
    have hlt : X t 0 < X t n := strictX t (by omega)
    obtain ⟨u,hu⟩ := quotient (Nat.le_of_lt hlt) e
    have up : 0 < u := by
      by_cases h0 : u = 0
      · rw [h0, Nat.mul_zero] at hu; omega
      · omega
    have h := Nat.mul_le_mul_left (2^n) up
    have h0 : 8 ≤ X t 0 := x_bound _
    rw [Nat.mul_one] at h
    omega
  simp only [triple, key, Nat.zero_mul, Nat.one_mul]
  by_cases h2 : X t 0 % 2^n = X t (2*n) % 2^n ∨ X t n % 2^n = X t (2*n) % 2^n
  · have pick : ∃ i, i < 2*n ∧ X t i % 2^n = X t (2*n) % 2^n ∧
                      X t n % 2^n = X t (i+n) % 2^n := by
      rcases h2 with h | h
      · exact ⟨0,by omega,h,by simp⟩
      · exact ⟨n,by omega,h,by rwa [show n+n=2*n by omega]⟩
    obtain ⟨i,hi,he,hnext⟩ := pick
    have hs2 : X t (2*n) ≤ 2^n*2^n := Nat.le_trans (monoX t (by omega)) hs3
    have h13 := successorX t hi hs2 he
    rw [show 2*n+n=3*n by omega, ← hnext] at h13
    by_cases h03 : X t 0 % 2^n = X t (3*n) % 2^n
    · have h14 := successorX t (by omega) hs3 h03
      rw [Nat.zero_add, show 3*n+n=4*n by omega] at h14
      have h04 : X t 0 % 2^n ≠ X t (4*n) % 2^n :=
        fun h => last_case t (by omega) hi hs3 he h03 hnext (h03.symm.trans h)
      exact Or.inr (Or.inr ⟨by decide,by decide,by decide,h01,h04,h14⟩)
    · exact Or.inr (Or.inl ⟨by decide,by decide,by decide,h01,h03,h13⟩)
  · exact Or.inl ⟨by decide,by decide,by decide,h01,
      fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩

theorem shifted_five (t n : Nat) (hn : 0 < n)
    (hs : x (t+3*n) ≤ 2^n*2^n) :
    ∃ a b c, a < b ∧ b < c ∧ c < 5 ∧
    ¬bitMatch false (t+a*n) (t+b*n) n ∧
    ¬bitMatch false (t+a*n) (t+c*n) n ∧
    ¬bitMatch false (t+b*n) (t+c*n) n := by
  have h : ∃ a b c, triple t n a b c := by
    rcases large_triple t n hn hs with h | h | h
    · exact ⟨0,1,2,h⟩
    · exact ⟨0,1,3,h⟩
    · exact ⟨0,1,4,h⟩
  obtain ⟨a,b,c,hab,hbc,hc,h1,h2,h3⟩ := h
  have lt (i j : Nat) (e : i < j) : t+i*n < t+j*n :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right e hn) t
  exact ⟨a,b,c,hab,hbc,hc,
    fun he => h1 ((match_mod n (lt a b hab)).mp he),
    fun he => h2 ((match_mod n (lt a c (Nat.lt_trans hab hbc))).mp he),
    fun he => h3 ((match_mod n (lt b c hbc)).mp he)⟩

theorem aligned_five (n : Nat) (hn : 3 ≤ n) :
    ∃ a b c, a < b ∧ b < c ∧ c < 5 ∧
    ¬bitMatch false (a*n) (b*n) n ∧
    ¬bitMatch false (a*n) (c*n) n ∧
    ¬bitMatch false (b*n) (c*n) n := by
  have h : ∃ a b c, triple 0 n a b c := by
    by_cases hl : 13 ≤ n
    · rcases large_triple 0 n (by omega) (by simpa [X] using third_bound hl) with h | h | h
      · exact ⟨0,1,2,h⟩
      · exact ⟨0,1,3,h⟩
      · exact ⟨0,1,4,h⟩
    have cases : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨
                 n=9 ∨ n=10 ∨ n=11 ∨ n=12 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,1,2,by unfold triple key X; decide⟩
    · exact ⟨0,2,3,by unfold triple key X; decide⟩
    all_goals exact ⟨0,1,2,by unfold triple key X; decide⟩
  obtain ⟨a,b,c,hab,hbc,hc,h1,h2,h3⟩ := h
  simp only [key, X, Nat.zero_add] at h1 h2 h3
  have lt (i j : Nat) (e : i < j) : i*n < j*n :=
    Nat.mul_lt_mul_of_pos_right e (by omega)
  exact ⟨a,b,c,hab,hbc,hc,
    fun he => h1 ((match_mod n (lt a b hab)).mp he),
    fun he => h2 ((match_mod n (lt a c (Nat.lt_trans hab hbc))).mp he),
    fun he => h3 ((match_mod n (lt b c hbc)).mp he)⟩

theorem two_bit_delay :
    key 0 2 0 = 0 ∧ key 0 2 1 = 2 ∧ key 0 2 2 = 0 ∧
    key 0 2 3 = 2 ∧ key 0 2 4 = 2 ∧ key 0 2 5 = 2 ∧
    key 0 2 6 = 1 := by decide

#print axioms shifted_five
#print axioms aligned_five
#print axioms two_bit_delay

end Antihydra.TeamE

