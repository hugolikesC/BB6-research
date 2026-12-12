import JumpLow
import jumps.AllBands295

/-!
Specialize the verified proposal to the actual six bands of line 125.
A failed proposal returns zero, so progress requires the ordinary fallback.
-/
namespace Check295.Jump
set_option autoImplicit false

theorem accepted125 (u : Nat) (s : Cursor) (n : Nat) :
    (proposal u s n).1 ≤ n ∧ (proposal u s n).2 = walk u (proposal u s n).1 s :=
  proposal_ok windows u s n

theorem complete125 {u n : Nat} {s : Cursor} (h : (proposal u s n).1 = n) :
    (proposal u s n).2 = walk u n s := by
  have p := (accepted125 u s n).2
  rw [h] at p
  exact p

#print axioms accepted125
#print axioms complete125
end Check295.Jump
