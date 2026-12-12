import writer.Anchor
import writer.Sound

namespace Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

theorem represents_anchor : Represents baseSum 0 initial anchor.cfg.Q := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,[],?_⟩
  · rw [setup.2]
    decide +kernel
  · rw [setup.2]
    exact initialBand (by decide +kernel)
  · simp [initial]

end Bell295.Writer
