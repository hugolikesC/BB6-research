import writer.Definitions
import writer.Chunks

/-! Check the named literals against the queue producer, preserving the
balanced tree of appends for the downstream proof of reader jumps. The
test compares every constructor and both arguments with no hashing. -/
namespace Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private def sameBatch : Batch → Batch → Bool
  | .one a b, .one c d => (a == c) && (b == d)
  | .pairs a b, .pairs c d => (a == c) && (b == d)
  | _, _ => false

private theorem sameBatch_sound {a b : Batch} (h : sameBatch a b = true) :
    a = b := by
  cases a <;> cases b <;> simp_all [sameBatch]

private def same : List Batch → List Batch → Bool
  | [], [] => true
  | a::as, b::bs => sameBatch a b && same as bs
  | _, _ => false

private theorem same_sound {xs ys : List Batch} (h : same xs ys = true) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [same]
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons b bs =>
      simp only [same,Bool.and_eq_true] at h
      rw [sameBatch_sound h.1,ih h.2]

theorem literalRuns_eq : literalRuns = runs := same_sound (by decide +kernel)

#print axioms literalRuns_eq

end Bell295.Writer
