import score.Numeric295
import gscore.Gate

/-!
The exact cursor endpoint, the warm producer, and the integer-power
enclosures together certify the second binary length of the actual score.
-/
namespace Check295.Scale295
open Bell295 Check295.Exact
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 8192

theorem score295 :
    ∃ n d k, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧ HasScore d k ∧ k ≤ n ∧
      BinaryScale k (hitExponent+4605) ∧ 2^(2^(10^250)) < k := by
  obtain ⟨s,E,past,vs,path,gate,hist,lvl,_,prior,m⟩ := exact_gate
  rw [prior] at hist
  obtain ⟨n,d,h⟩ := score_bound path gate hist lvl m
  exact ⟨n,d,queueScore s,h⟩

#print axioms score295
end Check295.Scale295
