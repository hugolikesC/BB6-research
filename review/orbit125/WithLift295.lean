import Compare295
import jumps.Lift295
import writer.Definitions

/-! Integration check. Specialization to the writer's exact sum and margin. -/
namespace Check295
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000

theorem lift_writer_entries {ms : List Mark} {vs : List Nat} {e : Nat}
    (entries : Matches baseSum margin 0 ms vs e)
    (bound : 48586+7*ms.length+100 ≤ H) (reads : Pass start ms) :
    ReadCert 48586 1 vs := by
  have hq : baseSum = q := by decide +kernel
  have hm : margin ≤ H := by decide +kernel
  rw [hq] at entries
  exact lift comparison entries bound hm reads

#print axioms lift_writer_entries
end Check295
