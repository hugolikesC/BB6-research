import jumps.Map295

/-! Evaluate the initial residue from the parity theorem. This avoids
expanding the recursive width and height functions at level 48586. -/
namespace Check295
open Bell295
set_option autoImplicit false

theorem start_eq_literal : start = ⟨1,phase 48586 0,1⟩ := by
  have p : Bell295.parity 48586 1 = 1 := by
    have lo := height_lower 48586
    have par := height_parity 48586
    unfold Bell295.parity
    omega
  rw [start,Bell295.phase,p]

end Check295
