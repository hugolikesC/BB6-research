import score.Enclose295
import gscore.Prefix
import writer.Anchor

/-!
The complete numerical estimates at the last read of line 295. The
only trace-dependent hypotheses are the gate level and the correspondence
of the accelerated prefix with its emitted queue values.
-/
namespace Check295.Scale295
open Bell295 Bell295.Writer Check295.Exact
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

theorem position : LogWindow hitLevel hitExponent 925 928 := by
  unfold LogWindow
  decide +kernel

theorem fib_bound :
    1890*(q*2^hitExponent) ≤ 1000*fib (hitLevel+4) ∧
    1000*fib (hitLevel+4) ≤ 1911*(q*2^hitExponent) :=
  ratio_295 (by decide +kernel) (by decide +kernel) position

theorem ratios {s : Queue} {vs : List Nat} (lvl : s.n = hitLevel)
    (m : Matches q margin 0 (expand leadIn) vs hitExponent) :
    Ratios295 s (seed.Q ++ warmOutputs ++ vs) (hitExponent+4603) (q*2^hitExponent) := by
  have length : (seed.Q ++ warmOutputs ++ vs).length = hitIndex+4 := by
    rw [List.length_append,List.length_append,anchor_facts.2.2.2.2,(matches_size m).1,lead_count]
    decide +kernel
  have enough : 2000*(warmOutputs.length+1) ≤ 2^26 := by
    rw [anchor_facts.2.2.2.2]
    decide +kernel
  exact anchored_ratios setup.1 setup.2 m (by decide +kernel) enough
    (by decide +kernel) lvl length fib_bound (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem score_bound {s : Queue} {vs E : List Nat}
    (path : Writes seed E s) (gate : Gate s)
    (hist : seed.Q ++ E = (seed.Q ++ warmOutputs ++ vs) ++ s.Q)
    (lvl : s.n = hitLevel) (m : Matches q margin 0 (expand leadIn) vs hitExponent) :
    ∃ n d, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧
      HasScore d (queueScore s) ∧ queueScore s ≤ n ∧
      BinaryScale (queueScore s) (hitExponent+4605) ∧ 2^(2^(10^250)) < queueScore s := by
  obtain ⟨n,d,halt,trace,z,score,le,scale⟩ := magnitude295 path gate hist (ratios lvl m)
  have tower := scale.double_lower (a:=10^250) (by decide +kernel) (by decide +kernel)
  exact ⟨n,d,halt,trace,z,score,le,scale,tower⟩

#print axioms score_bound
#print axioms ratios
end Check295.Scale295
