import writer.Anchor
import writer.Sound

namespace Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

theorem represents_anchor : Represents baseSum 0 initial anchor.cfg.Q := by
  refine ⟨by decide,by decide,by decide,?_,?_,[],?_⟩
  · rw [setup.2]
    decide
  · rw [setup.2]
    exact initialBand (by decide +kernel)
  · simp [initial]

/-- The exact output list is the warm prefix followed by a list that
matches every certified mark of the compressed stream. -/
theorem produced : Produced warmOutputs baseSum margin runs := by
  obtain ⟨vs,t,f,w,m⟩ := produce_sound represents_anchor produced_runs
  exact ⟨t,vs,f,concat setup.1 w,m⟩

#print axioms produced

end Bell295.Writer
