import score.DecimalCert295
import score.Final295

namespace Check295.Scale295
open Bell295 Check295.Exact
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 8192

theorem full_score295 :
    ∃ n d k, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧ HasScore d k ∧ k ≤ n ∧
      BinaryScale k (hitExponent+4605) ∧ DecimalScale k decimalLength ∧
      2^(2^(10^250)) < k := by
  obtain ⟨n,d,k,first,raw,z,sc,le,scale,lower⟩ := score295
  exact ⟨n,d,k,first,raw,z,sc,le,scale,decimal scale,lower⟩

#print axioms full_score295
end Check295.Scale295
