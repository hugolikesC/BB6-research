import score.Clock295
import score.ClockComparison
import gtime.Place

/-!
The raw first-halt time and exact terminal score satisfy a quadratic
relation to almost as many fractional bits as there are bits of score.
-/
namespace Check295.Scale295
open Bell295 Bell295.Clock Bell295.ScanScore Bell295.Aging Bell295.Writer Check295.Exact
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 8192

def precisionBits (r w : Nat) := w+9-12*(r+4620)

structure ComparisonData (T z r w : Nat) : Prop where
  law : Quadratic (r+4620) T z
  many : 3042 ≤ precisionBits r w
  close : Gap (z*z) (2^(precisionBits r w)*(6*T)) (2^(precisionBits r w)*(25*(z*z)))

private theorem stretch (r : Nat) : (r+4620)*12+3050 ≤ 2^(r+4604) := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    rw [show r.succ+4604=r+4604+1 by omega,Nat.pow_succ]
    omega

private theorem room {s : Queue} {past : List Nat} {r u : Nat}
    (ratio : Ratios295 s past (r+4603) u) :
    20*fib (s.n+4)+100 ≤ 2^(r+4620) := by
  unfold Ratios295 Ratios at ratio
  rw [show r+4620=r+4603+17 by omega,Nat.pow_add 2 (r+4603) 17]
  omega

private theorem derive {s : Queue} {n r u g p : Nat} {past : List Nat}
    (valid : Valid s) (gate : Gate s) (len : s.Q.length ≤ fib (s.n+4))
    (ratio : Ratios295 s past (r+4603) u)
    (z : ScoreData (queueScore s) r g) (eq : g=4598+p)
    (lo : 2^p*(baseSum-radius) ≤ s.Q.sum)
    (bound : DurationWindow n r s.Q.sum) :
    ComparisonData (clockAt n) (queueScore s) r g := by
  have tiny := (reserve_small z.scale eq).2
  have pos : 1 ≤ baseSum-radius := by decide +kernel
  have mass : (reserve r)^4 ≤ s.Q.sum := by
    have a := Nat.mul_le_mul_left (2^p) pos
    rw [Nat.mul_one] at a
    exact Nat.le_trans tiny (Nat.le_trans a lo)
  have law := quadratic (K:=r+4620) gate valid (by omega) (room ratio) len mass bound
  have lower := z.scale.2.1
  rw [show r+4605-1=r+4604 by omega] at lower
  have large := stretch r
  refine ⟨law,?_,?_⟩
  · unfold precisionBits
    omega
  · have exp : precisionBits r g + 12*(r+4620) = g+10-1 := by
      unfold precisionBits
      omega
    exact law.precision (by rw [exp]; exact z.high.1.2.1)

theorem precise295 :
    Recorded exactTime ∧ ComparisonData exactTime exactScore hitExponent totalPower := by
  obtain ⟨s,E,past,vs,w⟩ := witnessed
  have split := w.history
  obtain ⟨_,tr⟩ := w.written.weighted
  obtain ⟨ledger,_,len⟩ := tr.terminal w.gate split
  have roomLen : s.Q.length ≤ fib (s.n+4) := by omega
  have ratio : Ratios295 s past (hitExponent+4603) (q*2^hitExponent) := by
    rw [w.prior]
    exact ratios w.level w.marks
  obtain ⟨p,eq,lo,_⟩ := w.sum_window
  have data : ScoreData (queueScore s) hitExponent totalPower := w.score
  have ready := derive (w.written.valid valid_seed) w.gate roomLen ratio data eq lo w.time_gap
  have value := exact_value w.written w.gate w.history
  rw [w.level] at value
  rw [← value] at ready
  exact ⟨timed_digits,ready⟩

#print axioms precise295
end Check295.Scale295
