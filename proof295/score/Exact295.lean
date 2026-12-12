import score.Result295
import score.Value295
import gscore.Digits
import gscore.LowScore

/-!
The exact score is a finite expression in the queue model. Its size,
the leading and trailing digits, and the second decimal length are all
asserted about one raw computation.
-/
namespace Check295.Scale295
open Bell295 Bell295.ScanScore Bell295.Aging Check295.Exact
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

def exactScore : Nat := scoreAt seed hitLevel

def AtScore (n x : Nat) : Prop :=
  let w := powerAt hitLevel (hitIndex+4) originalTotal
  FirstHalt n ∧ ∃ d, ReachesIn tm n blank d ∧ d.q = .Z ∧
    HasScore d x ∧ x ≤ n ∧ HasTop x (w+10) ∧
    x % 2^3072 = scoreLow ∧ w % 2^3071 = powerLow ∧
    BinaryScale x (hitExponent+4605) ∧ DecimalScale x decimalLength ∧
    2^(2^(10^250)) < x

def Recorded (n : Nat) : Prop := AtScore n exactScore

private theorem substitute {x n : Nat} (eq : exactScore = x)
    (h : AtScore n x) : Recorded n :=
  Eq.mp (congrArg (AtScore n) eq.symm) h

theorem exact_ones295 : ∃ n, Recorded n := by
  obtain ⟨s,E,past,vs,h⟩ := witnessed
  have value := exact_value h.written h.gate h.history
  rw [h.level] at value
  have split := h.history
  rw [h.prior] at split
  obtain ⟨n,d,first,raw,z,score,le,scale,lower⟩ :=
    score_bound h.written h.gate split h.level h.marks
  have a := h.digits
  rw [h.total] at a
  have low := h.power_low a.1
  exact ⟨n,substitute value ⟨first,d,raw,z,score,le,a.2.1,h.score_low,low,scale,decimal scale,lower⟩⟩

#print axioms exact_ones295
end Check295.Scale295
