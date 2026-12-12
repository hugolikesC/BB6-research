import jumps.Lift295

/-!
The size condition in lift only needs the number of represented marks.
Its calculation is linear in the number of batches, irrespective of run lengths.
-/
namespace Check295
open Bell295 Bell295.Writer
set_option autoImplicit false

def sizeOfBatch : Batch → Nat
  | .one _ _ => 1
  | .pairs k _ => 2*k

def countMarks : List Batch → Nat
  | [] => 0
  | b::bs => sizeOfBatch b + countMarks bs

theorem pairMarks_length (u k : Nat) : (pairMarks u k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pairMarks,List.length_cons,ih]; omega

theorem marks_length (b : Batch) : b.marks.length = sizeOfBatch b := by
  cases b with
  | one => rfl
  | pairs k u => exact pairMarks_length u k

theorem countMarks_append (xs ys : List Batch) :
    countMarks (xs ++ ys) = countMarks xs + countMarks ys := by
  induction xs with
  | nil => simp [countMarks]
  | cons b bs ih => simp only [List.cons_append,countMarks,ih,Nat.add_assoc]

/-- An internal node may use literal child and parent counts. This keeps
the kernel from normalizing the appended lists to evaluate their lengths. -/
theorem countMarks_combine {xs ys : List Batch} {m n k : Nat}
    (left : countMarks xs = m) (right : countMarks ys = n) (sum : m+n=k) :
    countMarks (xs ++ ys) = k := by
  rw [countMarks_append,left,right,sum]

theorem expand_length (runs : List Batch) :
    (expand runs).length = countMarks runs := by
  induction runs with
  | nil => rfl
  | cons b bs ih => rw [expand,List.length_append,marks_length,ih,countMarks]

theorem lift_batches {runs : List Batch} {vs : List Nat} {e margin : Nat}
    (cmp : Comparison) (matchers : Matches q margin 0 (expand runs) vs e)
    (bound : 48586+7*countMarks runs+100 ≤ H) (mg : margin ≤ H)
    (passes : Pass start (expand runs)) : ReadCert 48586 1 vs :=
  lift cmp matchers (by rw [expand_length]; exact bound) mg passes

/-- Use any exact count of the represented entries to discharge lift's bound. -/
theorem length_of_count {runs : List Batch} {count : Nat} (eq : countMarks runs = count)
    (bound : 48586+7*count+100 ≤ H) : 48586+7*(expand runs).length+100 ≤ H := by
  rw [expand_length,eq]
  exact bound

/-- Reuse a producer's proof that its output equals the literal tree. -/
theorem length_via_tree {runs chunks : List Batch} {count : Nat}
    (produced : runs = chunks) (eq : countMarks chunks = count)
    (bound : 48586+7*count+100 ≤ H) : 48586+7*(expand runs).length+100 ≤ H := by
  rw [produced]
  exact length_of_count eq bound

end Check295
