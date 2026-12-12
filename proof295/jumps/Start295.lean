import jumps.Map295

/-! Evaluate the initial residue from the parity theorem. This avoids
expanding the recursive width and height functions at level 7558. -/
namespace Check295
open Bell295
set_option autoImplicit false

theorem start_eq_literal : start = ⟨4,phase 7558 0,2⟩ := by
  have p : Bell295.parity 7558 2 = 0 := by
    have lo := height_lower 7558
    have par := height_parity 7558
    unfold Bell295.parity
    omega
  rw [start,Bell295.phase,p]

end Check295
