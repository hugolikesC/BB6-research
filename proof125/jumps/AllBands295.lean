import jumps.Reset295
import jumps.Band0
import jumps.Band1
import jumps.Band2
import jumps.Band3
import jumps.Band4
import jumps.Band5

namespace Check295
theorem windows : CompleteWindows := by
  intro r hr f h0 h1
  have d : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover_ok _ _ _ band0 f h0 h1
  · exact cover_ok _ _ _ band1 f h0 h1
  · exact cover_ok _ _ _ band2 f h0 h1
  · exact cover_ok _ _ _ band3 f h0 h1
  · exact cover_ok _ _ _ band4 f h0 h1
  · exact cover_ok _ _ _ band5 f h0 h1
#print axioms windows
end Check295
