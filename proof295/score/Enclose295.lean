import score.Prefix295
import score.Ratios295
import Guard295

/-!
Bound the terminal Fibonacci number as a rational multiple of the scaled
anchor. This proof uses only integer powers. No floating-point or real
logarithm approximation is needed beyond the imported Fits theorems.
-/
namespace Check295
open Arith
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 40000

private theorem root_le {x y p : Nat} (pos : 0<p) (h : x^p ≤ y^p) : x ≤ y := by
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

private theorem exchange (x d p : Nat) : (x^d)^p = (x^p)^d := by
  rw [← Nat.pow_mul,Nat.mul_comm d p,Nat.pow_mul]

/-- Compare x/y from below with a/d. Here d also serves as the integer
exponent for the rational approximation to a power of two. -/
private theorem lower_ratio {x y p l u m v k d a : Nat}
    (hp : 0<p) (hd : 0<d) (fx : Fits x 1 p l u) (fy : Fits y 1 p m v)
    (gap : v*d + k*p ≤ l*d) (rational : a^d ≤ d^d*2^k) : a*y ≤ d*x := by
  have cx := fx.1
  have cy := fy.2
  simp only [Nat.one_pow,Nat.mul_one] at cx cy
  have ratio : y^d*2^k ≤ x^d := by
    apply root_le hp
    rw [Nat.mul_pow,exchange y,exchange x,← Nat.pow_mul 2 k p]
    calc
      _ ≤ (2^v)^d * 2^(k*p) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cy d)
      _ = 2^(v*d+k*p) := by rw [Nat.pow_add,Nat.pow_mul 2 v d]
      _ ≤ 2^(l*d) := Nat.pow_le_pow_right (by decide) gap
      _ ≤ _ := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left cx d
  apply root_le hd
  rw [Nat.mul_pow,Nat.mul_pow]
  calc
    _ ≤ d^d*2^k*y^d := Nat.mul_le_mul_right _ rational
    _ = d^d*(y^d*2^k) := by rw [Nat.mul_assoc,Nat.mul_comm (2^k)]
    _ ≤ _ := Nat.mul_le_mul_left _ ratio

private theorem upper_ratio {x y p l u m v k d a : Nat}
    (hp : 0<p) (hd : 0<d) (fx : Fits x 1 p l u) (fy : Fits y 1 p m v)
    (gap : u*d ≤ m*d + k*p) (rational : d^d*2^k ≤ a^d) : d*x ≤ a*y := by
  have cx := fx.2
  have cy := fy.1
  simp only [Nat.one_pow,Nat.mul_one] at cx cy
  have ratio : x^d ≤ y^d*2^k := by
    apply root_le hp
    rw [Nat.mul_pow,exchange x,exchange y,← Nat.pow_mul 2 k p]
    calc
      _ ≤ 2^(u*d) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left cx d
      _ ≤ 2^(m*d+k*p) := Nat.pow_le_pow_right (by decide) gap
      _ = (2^m)^d * 2^(k*p) := by rw [Nat.pow_add,Nat.pow_mul 2 m d]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cy d)
  apply root_le hd
  rw [Nat.mul_pow,Nat.mul_pow]
  calc
    _ ≤ d^d*(y^d*2^k) := Nat.mul_le_mul_left _ ratio
    _ = d^d*2^k*y^d := by rw [Nat.mul_comm (y^d) (2^k),← Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ rational

/-- The 2000E allowance covers the two Near errors after scaling by 1000. -/
def LogWindow (N e lo hi : Nat) :=
  (lo:Int)*P + 2000*Arith.E ≤ 1000*(phase N e - M) ∧
  1000*(phase N e - M) + 2000*Arith.E ≤ (hi:Int)*P

theorem fib_anchor_ratio {N e lo hi a b : Nat}
    (floor : 20000 ≤ N+4) (ceiling : N+4 ≤ H) (position : LogWindow N e lo hi)
    (low : a^1000 ≤ 1000^1000 * 2^lo)
    (high : 1000^1000 * 2^hi ≤ b^1000) :
    a*(q*2^e) ≤ 1000*Bell295.fib (N+4) ∧ 1000*Bell295.fib (N+4) ≤ b*(q*2^e) := by
  have fnear : Near (Bell295.fib (N+4)) (((N+4:Nat):Int)*M-A) := by
    have ne := near_general (N+4) 0 (by omega) ceiling (by decide)
    simpa only [if_true,shift,Int.sub_eq_add_neg,fib_eq] using ne
  have qnear : Near (q*2^e) (L+(e:Int)*P) := by
    have ne := near_core 1 e (by decide)
    change Near (1*q*2^e) (0+L+(e:Int)*P) at ne
    rw [Nat.one_mul,Int.zero_add] at ne
    exact ne
  have centered :
      ((N+4:Nat):Int)*M-A-(L+(e:Int)*P) = phase N e - M := by
    rw [phase,correction,Int.ofNat_add,Int.add_mul]
    omega
  obtain ⟨l,u,fx,xlow,xhigh⟩ := fnear
  obtain ⟨m,v,fy,ylow,yhigh⟩ := qnear
  unfold LogWindow at position
  have hp : 0<prec := Nat.pow_pos (by decide)
  have gl : v*1000 + lo*prec ≤ l*1000 := by
    apply Int.ofNat_le.mp
    simp only [Int.ofNat_add,Int.ofNat_mul,prec_eq]
    omega
  have gh : u*1000 ≤ m*1000 + hi*prec := by
    apply Int.ofNat_le.mp
    simp only [Int.ofNat_add,Int.ofNat_mul,prec_eq]
    omega
  exact ⟨lower_ratio hp (by decide) fx fy gl low,
    upper_ratio hp (by decide) fx fy gh high⟩

theorem ratio_295 {N e : Nat} (floor : 20000 ≤ N+4) (ceiling : N+4 ≤ H)
    (position : LogWindow N e 925 928) :
    1890*(q*2^e) ≤ 1000*Bell295.fib (N+4) ∧ 1000*Bell295.fib (N+4) ≤ 1911*(q*2^e) :=
  fib_anchor_ratio floor ceiling position (by decide +kernel) (by decide +kernel)

theorem ratio_125 {N e : Nat} (floor : 20000 ≤ N+4) (ceiling : N+4 ≤ H)
    (position : LogWindow N e 461 462) :
    1375*(q*2^e) ≤ 1000*Bell295.fib (N+4) ∧ 1000*Bell295.fib (N+4) ≤ 1380*(q*2^e) :=
  fib_anchor_ratio floor ceiling position (by decide +kernel) (by decide +kernel)

#print axioms ratio_295
#print axioms ratio_125
end Check295

/-!
Combine the independent enclosures of the Fibonacci number, the anchor
sum and the original prefix consumed by the terminal gate. All large powers
stay symbolic, including in applications to concrete certificate endpoints.
-/
namespace Bell295
open Writer
set_option autoImplicit false

theorem anchored_ratios {origin anchor s : Queue} {warm vs : List Nat} {ms : List Mark}
    {q margin e N K r lo hi a b : Nat}
    (path : Writes origin warm anchor) (base : anchor.Q.sum = q)
    (matched : Matches q margin 0 ms vs e)
    (thin : 2000*margin ≤ q) (enough : 2000*(warm.length+1) ≤ 2^26) (expo : 26 ≤ e)
    (level : s.n = N) (length : (origin.Q ++ warm ++ vs).length = K)
    (estimate : lo*(q*2^e) ≤ 1000*fib (N+4) ∧ 1000*fib (N+4) ≤ hi*(q*2^e))
    (low : a*2^r ≤ 1000*q) (high : 1000*q ≤ b*2^r)
    (short : 1000*(N + K + 100) ≤ 2^r) :
    Ratios s (origin.Q ++ warm ++ vs) (e+r) (q*2^e) lo hi a b := by
  have prior := prefix_bound path base matched thin
    (Nat.le_trans enough (Nat.pow_le_pow_right (by decide) expo))
  have power := scaled_anchor low high e
  unfold Ratios
  rw [level,length]
  exact ⟨estimate.1,estimate.2,power.1,power.2,prior.1,prior.2,
    Nat.le_trans short (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))⟩

#print axioms anchored_ratios
end Bell295

namespace Bell295
set_option autoImplicit false

/-- The exact range of scores having the stated second binary length. -/
theorem BinaryScale.powers {n r : Nat} (h : BinaryScale n r) :
    2^(2^(r-1)-1) ≤ n ∧ n < 2^(2^r-1) := by
  obtain ⟨k,⟨_,low,high⟩,_,l,u⟩ := h
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right l 1)) low,
    Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) (show k ≤ 2^r-1 by omega))⟩

theorem BinaryScale.smaller {n m r s : Nat} (a : BinaryScale n r) (b : BinaryScale m s)
    (gap : r<s) : n<m := by
  have le := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show r ≤ s-1 by omega)
  exact Nat.lt_of_lt_of_le a.powers.2
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right le 1)) b.powers.1)

theorem BinaryScale.double_lower {n r a : Nat} (h : BinaryScale n r)
    (first : 1 ≤ a) (gap : a+2 ≤ r) : 2^(2^a) < n := by
  have low : 2 ≤ (2:Nat)^a := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) first
  have bound := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show a+1 ≤ r-1 by omega)
  rw [Nat.pow_succ] at bound
  have enough := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
    (show 2^a+1 ≤ 2^(r-1)-1 by omega)
  rw [Nat.pow_succ] at enough
  have pos : 0 < (2:Nat)^(2^a) := Nat.pow_pos (by decide)
  have hn := h.powers.1
  omega

#print axioms BinaryScale.double_lower
end Bell295
