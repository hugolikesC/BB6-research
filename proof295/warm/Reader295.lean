import warm.Scan295
import writer.Definitions

/-! Direct Lean reduction on the actual prefix emitted by the writer.
The seed contributes four entries and the producer emits 3,072 more. -/
namespace Bell295
open WarmReader
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 28000000

theorem warm_count : Writer.warmOutputs.length = 3072 := by decide +kernel

theorem warm_scan :
    scan ([4,4,12,26] ++ Writer.warmOutputs) start 0 = some (7558,2) := by decide +kernel

theorem warm_reader (tail : List Nat) (h : ReadCert 7558 2 tail) :
    ReadCert 2 0 ([4,4,12,26] ++ Writer.warmOutputs ++ tail) :=
  scan_ok start_ok warm_scan tail h

#print axioms warm_count
#print axioms warm_reader
end Bell295
