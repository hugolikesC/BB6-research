import jumps.SizeLit295
import writer.ChunkEq

namespace Check295
open Bell295.Writer
set_option autoImplicit false

theorem size_bound : 7558+7*(expand runs).length+100 ≤ H := by
  rw [← literalRuns_eq]
  exact literal_size

#print axioms size_bound
end Check295
