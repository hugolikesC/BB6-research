import Solved295
import Claim

namespace Bell295
set_option autoImplicit false

/-- Both first halts and the exact comparison of the final tapes. -/
theorem both_halt :
    ∃ m k l r, 53561 < m+2*k ∧ 2*k+2 ≤ m ∧
    ReachesIn tm (m+2*k) blank (after true l r) ∧
    ReachesIn twin m blank (after false l r) ∧
    (∀ t, t < m+2*k → ¬ StopsAt tm blank t) ∧
    (∀ t, t < m → ¬ StopsAt twin blank t) := by
  obtain ⟨s,E,w,r⟩ := arith_ok
  exact two_from_arithmetic w r

#print axioms solved295
#print axioms both_halt
end Bell295
