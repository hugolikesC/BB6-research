import Front295
import Startup295

/-! Identify the final packed startup state with the encoded queue. -/
namespace Bell295
open Packed
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def zeros : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => add false (zeros k a)

private theorem zeroString (k a : Nat) : bits (zeros k a) = many false k (bits a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros, cell, ih]; rfl

private def packedRest : BaseR → Nat
  | [] => 0
  | .r2 :: r => add true (add true (add false (packedRest r)))
  | .r3 :: r => add true (add true (add true (add false (packedRest r))))
  | .r1 z :: r => zeros z (add true (add false (packedRest r)))

private theorem rest_ok (r : BaseR) : bits (packedRest r) = Rrest r := by
  induction r with
  | nil => exact empty
  | cons h r ih =>
    cases h <;> simp only [packedRest, Rrest, cell, zeroString, ih]

private theorem state_ok (r : BaseR) :
    decode ⟨.C,false,add false (packedRest r),0⟩ = baseEncode (.sARB,[],r) := by
  simp only [decode,baseEncode,Rword,Lword,cell,rest_ok,empty,push_blank]

theorem seeded : ReachesIn tm 53561 blank (queueEncode seed) := by
  change ReachesIn tm 53561 blank (baseEncode (.sARB, [],
    encBlocks [26,12,4,4] (repP 4 (.r1 3 :: baseT 1))))
  rw [← state_ok]
  exact startup

#print axioms seeded
end Bell295
