import score.Enclose295

/-!
Certify the decimal length of the decimal length using just two mixed-base
power inequalities. All large exponents are symbolic. The only calibration
beyond the binary proof is an integer enclosure for a power of ten.
-/
namespace Bell295
set_option autoImplicit false
set_option maxHeartbeats 2000000

def IsDecimalLength (n k : Nat) := 0<k ∧ 10^(k-1) ≤ n ∧ n < 10^k
def DecimalScale (n r : Nat) := ∃ k, IsDecimalLength n k ∧ IsDecimalLength k r

private theorem decimal_exists {n : Nat} (hn : 0<n) : ∃ k, IsDecimalLength n k := by
  have grow (k : Nat) : k < 10^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have aux (k : Nat) (h : n < 10^k) : ∃ j, IsDecimalLength n j := by
    induction k with
    | zero => rw [Nat.pow_zero] at h; omega
    | succ k ih =>
      by_cases lt : n < 10^k
      · exact ih lt
      · exact ⟨k+1,by omega,show 10^k ≤ n by omega,h⟩
  exact aux n (grow n)

theorem IsDecimalLength.unique {n k j : Nat}
    (a : IsDecimalLength n k) (b : IsDecimalLength n j) : k=j := by
  unfold IsDecimalLength at a b
  by_cases lt : k<j
  · have := Nat.pow_le_pow_right (by decide : 0<(10:Nat)) (show k ≤ j-1 by omega)
    omega
  by_cases gt : j<k
  · have := Nat.pow_le_pow_right (by decide : 0<(10:Nat)) (show j ≤ k-1 by omega)
    omega
  omega

theorem DecimalScale.unique {n r s : Nat} (a : DecimalScale n r) (b : DecimalScale n s) :
    r=s := by
  obtain ⟨x,l,r⟩ := a
  obtain ⟨y,m,s⟩ := b
  have eq := l.unique m
  subst y
  exact r.unique s

private theorem decimal_sandwich {n r T d : Nat} (scale : BinaryScale n r)
    (pos : 1 ≤ T) (lower : 2^d ≤ n) (lo : 4*10^(T-1) ≤ d)
    (hi : 2^(r+2) ≤ 10^(T+1)) : DecimalScale n T := by
  have upper := scale.powers.2
  have power : 0<(2:Nat)^d := Nat.pow_pos (by decide)
  obtain ⟨k,⟨kp,kl,kh⟩⟩ := decimal_exists (show 0<n by omega)
  have floor : 10^(10^(T-1)) ≤ n := by
    calc
      _ ≤ (2^4)^(10^(T-1)) := Nat.pow_le_pow_left (by decide) _
      _ = (2:Nat)^(4*10^(T-1)) := (Nat.pow_mul _ _ _).symm
      _ ≤ _ := Nat.le_trans (Nat.pow_le_pow_right (by decide) lo) lower
  have ceiling : n < 10^(10^T-1) := by
    have ten : 10 ≤ (10:Nat)^T := Nat.pow_le_pow_right (by decide : 0<(10:Nat)) pos
    rw [Nat.pow_add 2 r 2,show (2:Nat)^2=4 by decide,Nat.pow_succ] at hi
    have cmp : 2^r-1 ≤ 3*(10^T-1) := by omega
    apply Nat.lt_of_lt_of_le upper
    calc
      _ ≤ 2^(3*(10^T-1)) := Nat.pow_le_pow_right (by decide) cmp
      _ = ((2:Nat)^3)^(10^T-1) := Nat.pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  refine ⟨k,⟨kp,kl,kh⟩,pos,?_,?_⟩
  · by_cases h : k ≤ 10^(T-1)
    · have := Nat.pow_le_pow_right (by decide : 0<(10:Nat)) h
      omega
    omega
  · by_cases h : 10^T ≤ k
    · have := Nat.pow_le_pow_right (by decide : 0<(10:Nat)) (Nat.sub_le_sub_right h 1)
      omega
    omega

theorem decimal_295 {n r T : Nat} (scale : BinaryScale n r)
    (pos : 1 ≤ T) (lo : 10^T ≤ 2^r) (hi : 2^(r+2) ≤ 10^(T+1)) :
    DecimalScale n T := by
  have rp : 0<r := by obtain ⟨_,_,h,_,_⟩ := scale; exact h
  have p : (2:Nat)^r = 2^(r-1)*2 := by
    conv => lhs; rw [show r=r-1+1 by omega]
    exact Nat.pow_succ _ _
  have q : (10:Nat)^T = 10^(T-1)*10 := by
    conv => lhs; rw [show T=T-1+1 by omega]
    exact Nat.pow_succ _ _
  have power : 0 < (10:Nat)^(T-1) := Nat.pow_pos (by decide)
  exact decimal_sandwich scale pos scale.powers.1 (by omega) hi

theorem decimal_125 {s : Queue} {E past : List Nat} {q r T : Nat}
    (path : Writes origin125 E s) (gate : Gate s)
    (hist : origin125.Q ++ E = past ++ s.Q) (evidence : Ratios125 s past r q)
    (scale : BinaryScale (queueScore s) r)
    (pos : 1 ≤ T) (lo : 10^T ≤ 2^(r+1)) (hi : 2^(r+2) ≤ 10^(T+1)) :
    DecimalScale (queueScore s) T := by
  obtain ⟨e,tr⟩ := path.weighted
  obtain ⟨a,b,c⟩ := tr.general_terminal gate hist
  obtain ⟨d,eq,lower⟩ := tr.envelope.2.2
  have endCredit : credit s = s.n := by
    obtain ⟨v,Q,hs,_,_⟩ := gate
    have x : s.x = 1 := congrArg Queue.x hs
    unfold credit
    rw [x]
    simp
  rw [endCredit] at eq
  change fib (s.n+4) = 13 + past.sum + past.length + E.length at a
  change 2*e+s.n+past.length = 3*E.length+2 at b
  change s.Q.length+past.length = 4+E.length at c
  change e+3+s.Q.length = d+s.n+E.length+4 at eq
  change 91*2^d ≤ s.Q.sum at lower
  have bot := gate.score_lower
  unfold Ratios125 Ratios at evidence
  have sharpened : 4*2^r ≤ 5*d := by omega
  have qpow : (10:Nat)^T = 10^(T-1)*10 := by
    conv => lhs; rw [show T=T-1+1 by omega]
    exact Nat.pow_succ _ _
  rw [Nat.pow_succ] at lo
  exact decimal_sandwich scale pos (d:=d) (by omega) (by omega) hi

#print axioms decimal_295
#print axioms decimal_125
end Bell295

namespace Check295
open Arith
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem power_reflect {x y p : Nat} (pos : 0<p) (h : x^p ≤ y^p) : x ≤ y := by
  by_cases le : x ≤ y
  · exact le
  have lt : y < x := by omega
  cases p with
  | zero => omega
  | succ p =>
    have a := Nat.pow_le_pow_left (Nat.le_of_lt lt) p
    have b : 0<x^p := Nat.pow_pos (by omega)
    have c := Nat.mul_lt_mul_of_pos_left lt b
    have d := Nat.mul_le_mul_right y a
    rw [Nat.pow_succ,Nat.pow_succ] at h
    omega

private theorem exchange_decimal (d p : Nat) : (10^d)^p = ((10:Nat)^p)^d := by
  rw [← Nat.pow_mul,Nat.mul_comm d p,Nat.pow_mul]

theorem decimal_window {p l u T b r : Nat} (hp : 0<p) (bounds : Fits 10 1 p l u)
    (low : u*T ≤ b*p) (high : (r+2)*p ≤ l*(T+1)) :
    10^T ≤ 2^b ∧ 2^(r+2) ≤ 10^(T+1) := by
  obtain ⟨a,z⟩ := bounds
  simp only [Nat.one_pow,Nat.mul_one] at a z
  constructor
  · apply power_reflect hp
    rw [exchange_decimal,← Nat.pow_mul 2 b p]
    calc
      _ ≤ (2^u)^T := Nat.pow_le_pow_left z _
      _ = (2:Nat)^(u*T) := (Nat.pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) low
  · apply power_reflect hp
    rw [exchange_decimal,← Nat.pow_mul 2 (r+2) p]
    calc
      _ ≤ 2^(l*(T+1)) := Nat.pow_le_pow_right (by decide) high
      _ = ((2:Nat)^l)^(T+1) := Nat.pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left a _

#print axioms decimal_window
end Check295
