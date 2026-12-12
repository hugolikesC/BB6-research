import blocks.Piece
import score.Data125
import writer.Interface

/-!
Each mark records how much the exponent changes. A pair therefore costs
three bits regardless of its parity flag. This sum determines every Matches
endpoint and is computable without expanding any repeated run.
-/
namespace Check295
open Bell295.Writer
set_option autoImplicit false

def sumBits : List Mark → Nat
  | [] => 0
  | m::ms => m.bits + sumBits ms

def weightBatch : Batch → Nat
  | .one b _ => b
  | .pairs k _ => 3*k

def countBits : List Batch → Nat
  | [] => 0
  | b::bs => weightBatch b + countBits bs

theorem sumBits_append (xs ys : List Mark) :
    sumBits (xs ++ ys) = sumBits xs + sumBits ys := by
  induction xs with
  | nil => simp [sumBits]
  | cons x xs ih => simp only [List.cons_append,sumBits,ih,Nat.add_assoc]

theorem sumBits_pair (u k : Nat) : sumBits (pairMarks u k) = 3*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pairMarks,sumBits,ih]; omega

theorem bits_of_batch (b : Batch) : sumBits b.marks = weightBatch b := by
  cases b with
  | one => rfl
  | pairs k u => exact sumBits_pair u k

theorem expand_bits (bs : List Batch) : sumBits (expand bs) = countBits bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [expand,sumBits_append,bits_of_batch,ih,countBits]

theorem countBits_append (xs ys : List Batch) :
    countBits (xs ++ ys) = countBits xs + countBits ys := by
  induction xs with
  | nil => simp [countBits]
  | cons x xs ih => simp only [List.cons_append,countBits,ih,Nat.add_assoc]

theorem countBits_combine {xs ys : List Batch} {m n k : Nat}
    (left : countBits xs = m) (right : countBits ys = n) (sum : m+n=k) :
    countBits (xs ++ ys) = k := by
  rw [countBits_append,left,right,sum]

theorem matches_bits {q margin e f : Nat} {ms : List Mark} {vs : List Nat}
    (h : Matches q margin e ms vs f) : e + sumBits ms = f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [sumBits,← Nat.add_assoc,ih]

theorem exponent_before_tail {bs : List Batch} {past tail : List Mark}
    (eq : expand bs = past ++ tail) (last : sumBits tail = 4) :
    sumBits past + 4 = countBits bs := by
  rw [← expand_bits,eq,sumBits_append,last]

theorem prefix_match_exponent {q margin e : Nat} {bs : List Batch}
    {past tail : List Mark} {vs : List Nat} (eq : expand bs = past ++ tail)
    (last : sumBits tail = 4) (h : Matches q margin 0 past vs e) :
    e + 4 = countBits bs := by
  have value := matches_bits h
  rw [Nat.zero_add] at value
  rw [← value]
  exact exponent_before_tail eq last

#print axioms prefix_match_exponent
end Check295


/-!
The retained-front producer never inspects newly appended items. Each
advance or front deletion changes 3·marks − 2·bits by one. Every other
transition preserves that difference, even when an arbitrary number of
repeated pairs is represented by a single batch.
-/
namespace Check295.Pieces
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem next_bits {s t : Control} {a : List Batch} (h : s.next = some (t,a)) :
    2*countBits a + t.n + s.front.length = 3*countMarks a + t.front.length + s.n := by
  rcases s with ⟨n,b,c,x,p,f⟩
  cases f <;> simp only [Control.next] at h <;> repeat' split at h
  all_goals cases h <;>
    simp only [countBits,weightBatch,countMarks,sizeOfBatch,List.length_cons,List.length_nil] <;>
    omega

theorem Flow.bits {s t : Control} {a : List Batch} (h : Flow s t a) :
    2*countBits a + t.n + s.front.length = 3*countMarks a + t.front.length + s.n := by
  induction h with
  | done => simp [countBits,countMarks,Nat.add_comm]
  | next step _ ih =>
    have head := next_bits step
    rw [countBits_append,countMarks_append]
    omega

theorem Piece.bits {p q : Point} {old : List Nat} (h : Piece p q old) :
    ∃ a, Flow (fill p.s old) q.s a ∧ p.i + countMarks a = q.i ∧ replay a p.r = q.r ∧
      2*countBits a + q.s.n + p.s.front.length + old.length + 3*p.i =
      3*q.i + q.s.front.length + p.s.n := by
  obtain ⟨a,f,num,r⟩ := h
  refine ⟨a,f,num,r,?_⟩
  have formula := f.bits
  simp only [fill,List.length_append] at formula
  omega

#print axioms Piece.bits
end Check295.Pieces

namespace Check295.Scale125
open Bell295.Writer Check295.Pieces
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 16384

private theorem numeric_bits :
    2*(hitExponent+4) + 18614 + 8615 = 3*hitCount + 1 + 18 := by decide +kernel

theorem flow_exponent {s t : Control} {a : List Batch}
    (flow : Flow s t a) (n₀ : s.n = 18) (n₁ : t.n = 18614)
    (f₀ : s.front.length = 8615) (f₁ : t.front.length = 1)
    (marks : countMarks a = hitCount) : countBits a = hitExponent+4 := by
  have eq := flow.bits
  rw [n₀,n₁,f₀,f₁,marks,← numeric_bits] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    (Nat.add_right_cancel (Nat.add_right_cancel eq))

theorem prefix_exp {a : List Batch} {ms tail : List Mark}
    {q mg e : Nat} {vs : List Nat}
    (total : countBits a = hitExponent+4) (cut : expand a = ms ++ tail)
    (last : sumBits tail = 4) (matched : Matches q mg 0 ms vs e) :
    e = hitExponent := by
  exact Nat.add_right_cancel ((prefix_match_exponent cut last matched).trans total)

#print axioms flow_exponent
#print axioms prefix_exp
end Check295.Scale125
