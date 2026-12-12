import score.TimeRatio295

/-!
Exact prefixes of the quotient of the clock by the squared raw score.
The comparison in score.TimeRatio295 supplies the rational error bound.
Oddness of the score makes its endpoints strict. This extra step lets us
round at every multiplier up to the full bound that is not a multiple of six.
All divisions below are natural number divisions.
-/
namespace Check295.Exact
open Bell295 Bell295.Clock Bell295.Writer Bell295.Aging Check295.Scale295
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option exponentiation.threshold 8192

private theorem reserve_margin (r : Nat) :
    1000 * (12*(r+4620)+20) ≤ 2^(r+4603) := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    rw [show r.succ+4603=r+4603+1 by omega,Nat.pow_succ]
    omega

/-- Bound the number of accurate bits itself using the terminal ledger. -/
private theorem ratio_capacity {s : Queue} {L : List Nat} {q g r : Nat}
    (rat : Ratios295 s L (r+4603) q)
    (eq : 2*g + (s.n-1) + 4*L.length + 3*(8+L.sum) = 3*fib (s.n+4)) :
    IsLength (precisionBits r g) (r+4605) := by
  have margin := reserve_margin r
  unfold Ratios295 Ratios at rat
  unfold IsLength precisionBits
  rw [show r+4605-1=r+4603+1 by omega,show r+4605=r+4603+2 by omega,
      Nat.pow_succ,Nat.pow_add 2 (r+4603) 2]
  omega

theorem ratio_capacity295 :
    IsLength (precisionBits hitExponent totalPower) (hitExponent+4605) := by
  obtain ⟨s,E,past,vs,w⟩ := witnessed
  have rat : Ratios295 s past (hitExponent+4603) (q*2^hitExponent) := by
    rw [w.prior]
    exact ratios w.level w.marks
  have h := ratio_capacity (r:=hitExponent) rat (w.digits.1.terminal w.gate w.history).2.1
  rw [w.total] at h
  exact h

private theorem odd_square {z : Nat} (low : z % 2^3072 = scoreLow) :
    (z*z)%2 = 1 := by
  have odd : z%2=1 := by
    have dv : (2:Nat) ∣ 2^3072 := ⟨2^3071,by decide +kernel⟩
    rw [← Nat.mod_mod_of_dvd z dv,low]
    decide +kernel
  rw [Nat.mul_mod,odd]

private theorem contract {x y D N m : Nat} (le : m ≤ N) (pos : 0<D)
    (h : N*x < N*y + D) : m*x < m*y + D := by
  have sub := Nat.mul_le_mul_right (x-y) le
  rw [Nat.mul_sub,Nat.mul_sub] at sub
  omega

private theorem shrink {x y D p m : Nat} (le : m ≤ 2^p) (pos : 0<p)
    (odd : D%2=1) (h : 2^p*x ≤ 2^p*y + D) : m*x < m*y + D := by
  have even (a : Nat) : 2^p*a%2=0 := by
    obtain ⟨j,rfl⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    exact Nat.mod_eq_zero_of_dvd ⟨_,rfl⟩
  have strict : 2^p*x < 2^p*y + D := by
    have left := even x
    have right := even y
    omega
  exact contract le (by omega) strict

private theorem spacing {u v D : Nat} (a : u*D < v*D + D) : u ≤ v := by
  by_cases hi : v+1 ≤ u
  · have bad := Nat.mul_le_mul_right D hi
    rw [Nat.add_mul,Nat.one_mul] at bad
    omega
  · omega

private theorem no_representation {T D m n : Nat} (pos : 0<m) (ne : 6*T ≠ 25*D)
    (a : m*(6*T) < m*(25*D) + D) (b : m*(25*D) < m*(6*T) + D)
    (eq : m*T = n*D) : False := by
  apply ne
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [Nat.mul_left_comm m 6,← Nat.mul_assoc m 25,Nat.mul_comm m 25,eq,← Nat.mul_assoc 6] at a b ⊢
  exact congrArg (fun k => k*D) (Nat.le_antisymm (spacing a) (spacing b))

private theorem floor_between {a D n : Nat} (pos : 0<D) (lo : n*D ≤ a) (hi : a < n*D+D) :
    a/D=n := by
  have left := (Nat.le_div_iff_mul_le pos).mpr lo
  have right := (Nat.div_lt_iff_lt_mul pos).mpr (show a < (n+1)*D by
    rw [Nat.add_mul,Nat.one_mul]
    exact hi)
  omega

private theorem divide {T D m : Nat} (pos : 0<D) (nz : m%6 ≠ 0)
    (a : m*(6*T) < m*(25*D) + D) (b : m*(25*D) < m*(6*T) + D) :
    m*T/D = 25*m/6 := by
  rw [Nat.mul_left_comm m 6,← Nat.mul_assoc m 25,Nat.mul_comm m 25] at a b
  have lo := Nat.mul_le_mul_right D (show 6*(25*m/6)+1 ≤ 25*m by omega)
  have hi := Nat.mul_le_mul_right D (show 25*m ≤ 6*(25*m/6)+5 by omega)
  rw [Nat.add_mul,Nat.mul_assoc 6,Nat.one_mul] at lo
  rw [Nat.add_mul,Nat.mul_assoc 6] at hi
  exact floor_between pos (by omega) (by omega)

private theorem power_residue {b : Nat} (base : b%3 ≠ 0) (d : Nat) : b^d%6 ≠ 0 := by
  have h : b^d%3 ≠ 0 := by
    induction d with
    | zero => exact (by decide : (1:Nat)%3 ≠ 0)
    | succ d ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases (show b%3=1 ∨ b%3=2 by omega) with h|h <;> rw [h] <;> omega
  omega

/-- A small rational lower bound for the base-ten logarithm of two. -/
private theorem decimal_fit {d p : Nat} (le : 1000*d ≤ 301*p) : 10^d ≤ 2^p := by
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

private theorem decimal_six (d : Nat) : (25*10^(d+2)/6)%10 = 6 := by
  have residue : (25*10^(d+2))%60=40 := by
    induction d with
    | zero => decide
    | succ d ih =>
      rw [show d.succ+2=d+2+1 by omega,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod _ 10,ih]
  omega

/-- Exact floors of scaled ratios, including explicit binary and decimal places.
The denominator is the square of the actual number of marked cells. -/
structure QuotientDigits (T z r g : Nat) : Prop where
  capacity : IsLength (precisionBits r g) (r+4605)
  distinct : 6*T ≠ 25*(z*z)
  strict : 2^(precisionBits r g)*(6*T) < 2^(precisionBits r g)*(25*(z*z)) + z*z ∧
      2^(precisionBits r g)*(25*(z*z)) < 2^(precisionBits r g)*(6*T) + z*z
  denominator : ∀ a b : Nat, 0<b → b*T = a*(z*z) → 2^(precisionBits r g) < b
  scaled : ∀ m : Nat, m ≤ 2^(precisionBits r g) → m%6 ≠ 0 → m*T/(z*z) = 25*m/6
  floor : T/(z*z) = 4
  binary : ∀ d : Nat, d ≤ precisionBits r g → 2^d*T/(z*z) = 25*2^d/6
  decimal : ∀ d : Nat, 1000*d ≤ 301*precisionBits r g → 10^d*T/(z*z) = 25*10^d/6
  tenths : 10*T/(z*z) = 41
  sixes : ∀ d : Nat, 2 ≤ d → 1000*d ≤ 301*precisionBits r g → (10^d*T/(z*z))%10 = 6
  places : 2^(r+4602) ≤ 301*precisionBits r g/1000

/-- An independent proof of the sign would settle the remaining multipliers.
Here the decrement moves an exact multiple of six into the previous bin. -/
theorem QuotientDigits.floor_below {T z r g : Nat} (h : QuotientDigits T z r g)
    (below : 6*T < 25*(z*z)) {m : Nat} (pos : 0<m) (le : m ≤ 2^(precisionBits r g)) :
    m*T/(z*z) = (25*m-1)/6 := by
  have dp : 0<z*z := by omega
  have a := Nat.mul_lt_mul_of_pos_left below pos
  have b := contract le dp h.strict.2
  rw [Nat.mul_left_comm m 6,← Nat.mul_assoc m 25,Nat.mul_comm m 25] at a b
  have lo := Nat.mul_le_mul_right (z*z) (show 6*((25*m-1)/6)+1 ≤ 25*m by omega)
  have hi := Nat.mul_le_mul_right (z*z) (show 25*m ≤ 6*((25*m-1)/6)+6 by omega)
  rw [Nat.add_mul,Nat.mul_assoc 6,Nat.one_mul] at lo
  rw [Nat.add_mul,Nat.mul_assoc 6] at hi
  exact floor_between dp (by omega) (by omega)

private theorem certify {T z r g : Nat} (law : ComparisonData T z r g)
    (cap : IsLength (precisionBits r g) (r+4605)) (low : z % 2^3072 = scoreLow) :
    QuotientDigits T z r g := by
  have odd := odd_square low
  clear low
  have big := law.many
  have h (m : Nat) (le : m ≤ 2^(precisionBits r g)) :=
    And.intro (shrink le (by omega) odd law.close.1) (shrink le (by omega) odd law.close.2)
  have scale (m : Nat) (le : m ≤ 2^(precisionBits r g)) (nz : m%6 ≠ 0) :
      m*T/(z*z) = 25*m/6 :=
    divide (by omega) nz (h m le).1 (h m le).2
  have dec (d : Nat) (le : 1000*d ≤ 301*precisionBits r g) : 10^d*T/(z*z) = 25*10^d/6 :=
    scale _ (decimal_fit le) (power_residue (by decide) _)
  have ne : 6*T ≠ 25*(z*z) := by omega
  refine ⟨cap,ne,h _ (Nat.le_refl _),?_,scale,?_,?_,dec,dec 1 (by omega),?_,?_⟩
  · intro a b pos eq
    by_cases le : b ≤ 2^(precisionBits r g)
    · exact False.elim (no_representation pos ne (h b le).1 (h b le).2 eq)
    · omega
  · have f := scale 1 (Nat.pow_pos (by decide)) (by decide)
    rw [Nat.one_mul] at f
    exact f
  · exact fun d le => scale _ (Nat.pow_le_pow_right (by decide) le) (power_residue (by decide) _)
  · intro d ge le
    rw [dec d le]
    obtain ⟨n,rfl⟩ : ∃ n, d=n+2 := ⟨d-2,by omega⟩
    exact decimal_six n
  · have lo := cap.2.1
    rw [show r+4605-1=r+4602+2 by omega,Nat.pow_add 2 (r+4602) 2] at lo
    omega

/-- The raw first halt and all the certified quotient digits belong to one run. -/
theorem clock_quotient295 :
    Recorded exactTime ∧ QuotientDigits exactTime exactScore hitExponent totalPower := by
  obtain ⟨run,law⟩ := precise295
  refine ⟨run,?_⟩
  obtain ⟨_,_,_,_,_,_,_,low,_⟩ := run
  exact certify law ratio_capacity295 low

#print axioms ratio_capacity295
#print axioms QuotientDigits.floor_below
#print axioms clock_quotient295
end Check295.Exact
