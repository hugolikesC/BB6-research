import blocks.Beginning
import variants.Link

namespace Bell295
set_option autoImplicit false

/-- Blank two-sided tape, six nonhalting states, the step into Z included. -/
theorem solved125 : ∃ n, 52581 < n ∧ Variants.First Variants.tab125 n := by
  obtain ⟨s,E,w,r⟩ := Check295.Pieces.arithmetic
  exact Variants.from125 w r

#print axioms solved125
end Bell295
