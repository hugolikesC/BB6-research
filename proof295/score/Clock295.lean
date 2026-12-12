import score.Exact295
import gtime.Exact

/-! Both recursive expressions are about the first and only halt. -/
namespace Check295.Scale295
open Check295.Exact
set_option autoImplicit false

theorem timed_digits : Recorded exactTime := by
  obtain ⟨n,h⟩ := exact_ones295
  exact Eq.mp (congrArg Recorded (first_unique h.1 first_halt_clock)) h

#print axioms timed_digits
end Check295.Scale295
