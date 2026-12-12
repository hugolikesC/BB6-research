import blocks.Compact
import blocks.Finish
import old.Full
import jumps.Start295

namespace Check295.Pieces
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 32768

theorem beginning : Represents baseSum 0 (fill first.s input) anchor.cfg.Q :=
  representation (p:=first) (vs:=input) (orig:=Check125.WarmTrace.numbers)
    rfl (by decide +kernel) Check125.WarmTrace.front_ok

theorem first_cursor : first.r = .more start := by
  rw [start_eq_literal]
  decide +kernel

theorem last_bound : 48586+7*last.i+100 ≤ H := by decide +kernel

theorem arithmetic :
    ∃ t E, Writes seed125 E t ∧ ReadCert 4 1 ([4,12,26,49] ++ E) :=
  finish ⟨rfl,rfl,rfl⟩ beginning first_cursor rfl last_bound complete

#print axioms beginning
#print axioms arithmetic
end Check295.Pieces
