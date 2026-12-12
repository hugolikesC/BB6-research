import gtime.Balance

/-!
Integer division of the clock by the score, assuming a second-order clock
bound. The correction D is abstract. Its residue rules out exact ties in
the main term. Evenness of the final binary multiplier also allows the
endpoint where the original error bound is weak.
-/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

theorem adjusted_offset_mod (l n b c : Nat) :
    (9800*(l+n+n%2)+37800*b+72800*c+273719)%7 = 5 := by omega

private theorem reduce_scale {x y z N m : Nat} (pos : 0<z) (le : m ≤ N)
    (h : N*x ≤ N*y+z) : m*x ≤ m*y+z ∧ (m*x < m*y+z ∨ m=N) := by
  by_cases eq : m=N
  · subst m
    exact ⟨h,Or.inr rfl⟩
  have strict : m*x < m*y+z := by
    by_cases xy : x ≤ y
    · have := Nat.mul_le_mul_left m xy
      omega
    · have sub := Nat.mul_lt_mul_of_pos_right (show m<N by omega) (show 0<x-y by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at sub
      omega
  exact ⟨Nat.le_of_lt strict,Or.inl strict⟩

private theorem corrected {T z D p : Nat}
    (h : Gap z (2^p*(1176*T+D*z)) (2^p*(4900*(z*z))))
    (zp : 0<z) (res : D%7=5) (hp : 1≤p) :
    6*T < 25*(z*z) ∧ D < 4900*z ∧ (4900*z-D)%7=2 := by
  have big : 2^1 ≤ (2:Nat)^p := Nat.pow_le_pow_right (by decide) hp
  have a := (reduce_scale zp (show 1 ≤ 2^p by omega) h.1).2
  rw [Nat.one_mul,Nat.one_mul] at a
  have offset := Nat.mul_le_mul_right z (show 5 ≤ D by omega)
  have bound : D ≤ 4900*z := by
    by_cases gt : 4900*z+1 ≤ D
    · have cmp := Nat.mul_le_mul_right z gt
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4900] at cmp
      omega
    · omega
  omega

private theorem round_adjusted {A B z : Nat} (pos : 0<z) (res : B%1176 ≠ 0)
    (g : Gap z (1176*A) (B*z)) (edge : 1176*A < B*z+z ∨ B%2=0) :
    A/z = B/1176 := by
  unfold Gap at g
  have low := Nat.mul_le_mul_right z (show 1176*(B/1176)+1 ≤ B by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 1176] at low
  have lo := (Nat.le_div_iff_mul_le pos).mpr (show (B/1176)*z ≤ A by omega)
  have hi := (Nat.div_lt_iff_lt_mul pos).mpr (show A < (B/1176+1)*z by
    rw [Nat.add_mul,Nat.one_mul]
    rcases edge with strict|even
    · have high := Nat.mul_le_mul_right z (show B ≤ 1176*(B/1176)+1175 by omega)
      rw [Nat.add_mul,Nat.mul_assoc 1176] at high
      omega
    · have high := Nat.mul_le_mul_right z (show B ≤ 1176*(B/1176)+1174 by omega)
      rw [Nat.add_mul,Nat.mul_assoc 1176] at high
      omega)
  omega

private theorem scale_adjusted {T z D p m : Nat}
    (h : Gap z (2^p*(1176*T+D*z)) (2^p*(4900*(z*z))))
    (zp : 0<z) (hp : 1≤p) (bound : D < 4900*z)
    (le : m ≤ 2^p) (r : (m*(4900*z-D))%1176 ≠ 0) :
    m*T/z = m*(4900*z-D)/1176 := by
  have a := reduce_scale zp le h.1
  have b := (reduce_scale zp le h.2).1
  have split : 4900*(z*z) = (4900*z-D)*z + D*z := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt bound),Nat.mul_assoc]
  rw [split,Nat.mul_add m (1176*T),Nat.mul_add m ((4900*z-D)*z),
    Nat.mul_left_comm m 1176,← Nat.mul_assoc m (4900*z-D)] at a b
  apply round_adjusted zp r
  · unfold Gap
    omega
  · rcases a.2 with strict|eq
    · exact Or.inl (by omega)
    · right
      obtain ⟨j,rfl⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
      rw [eq,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
      exact Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩

private theorem power_seven {b : Nat} (hb : b=2 ∨ b=10) (k : Nat) : b^k%7 ≠ 0 := by
  induction k with
  | zero => exact (by decide : (1:Nat)%7 ≠ 0)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases hb with rfl|rfl <;> omega

private theorem decimal_room {d p : Nat} (le : 1000*d ≤ 301*p) : 10^d ≤ 2^p := by
  have cmp : ((10:Nat)^d)^1000 ≤ (2^p)^1000 := by
    calc
      _ = 10^(1000*d) := by rw [← Nat.pow_mul,Nat.mul_comm d]
      _ ≤ 10^(301*p) := Nat.pow_le_pow_right (by decide) le
      _ = (10^301)^p := Nat.pow_mul _ _ _
      _ ≤ (2^1000)^p := Nat.pow_le_pow_left (by decide +kernel) p
      _ = _ := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 1000]
  by_cases h : 10^d ≤ 2^p
  · exact h
  · exact False.elim (Nat.not_lt.mpr cmp (Nat.pow_lt_pow_left (by omega) (by decide)))

/-- Every floor is a division of natural numbers. In particular the last
binary digit may be taken at index p, with no loss of a bit. -/
structure AdjustedDigits (T z D p : Nat) : Prop where
  below : 6*T < 25*(z*z)
  offset : D < 4900*z
  residue : (4900*z-D)%7=2
  nondivisible : ¬ 7 ∣ (4900*z-D)
  scaled_nonzero : ∀ m : Nat, m ≤ 2^p → (m*(4900*z-D))%1176 ≠ 0 →
      m*T/z = m*(4900*z-D)/1176
  scaled : ∀ m : Nat, 0<m → m ≤ 2^p → (¬ 7 ∣ m) → m*T/z = m*(4900*z-D)/1176
  floor : T/z = (4900*z-D)/1176
  binary : ∀ k : Nat, k ≤ p → 2^k*T/z = 2^k*(4900*z-D)/1176
  penultimate : 2^(p-1)*T/z = 2^(p-1)*(4900*z-D)/1176
  decimal : ∀ k : Nat, 10^k ≤ 2^p → 10^k*T/z = 10^k*(4900*z-D)/1176
  decimal_prefix : ∀ k : Nat, 1000*k ≤ 301*p → 10^k*T/z = 10^k*(4900*z-D)/1176

theorem adjusted_division {T z D p : Nat}
    (h : Gap z (2^p*(1176*T+D*z)) (2^p*(4900*(z*z))))
    (zp : 0<z) (res : D%7=5) (hp : 1≤p) :
    AdjustedDigits T z D p := by
  obtain ⟨below,bound,r⟩ := corrected h zp res hp
  have scale (m : Nat) (le : m ≤ 2^p) (nz : m%7 ≠ 0) :
      m*T/z = m*(4900*z-D)/1176 := by
    have mod7 : (m*(4900*z-D))%7 ≠ 0 := by
      rw [Nat.mul_mod,r]
      omega
    exact scale_adjusted h zp hp bound le (by omega)
  have binary (k : Nat) (le : k ≤ p) : 2^k*T/z = 2^k*(4900*z-D)/1176 :=
    scale (2^k) (Nat.pow_le_pow_right (by decide) le) (power_seven (Or.inl rfl) k)
  have decimal (k : Nat) (le : 10^k ≤ 2^p) : 10^k*T/z = 10^k*(4900*z-D)/1176 :=
    scale (10^k) le (power_seven (Or.inr rfl) k)
  refine ⟨below,bound,r,?_,fun _ => scale_adjusted h zp hp bound,?_,?_,binary,binary _ (Nat.sub_le _ _),decimal,?_⟩
  · intro bad
    have := Nat.mod_eq_zero_of_dvd bad
    omega
  · exact fun m _ le nz => scale m le (fun bad => nz (Nat.dvd_of_mod_eq_zero bad))
  · have f := binary 0 (Nat.zero_le _)
    simpa only [Nat.pow_zero,Nat.one_mul] using f
  · exact fun k le => decimal k (decimal_room le)

#print axioms adjusted_offset_mod
#print axioms adjusted_division
end Bell295.Clock
