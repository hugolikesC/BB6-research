import gscore.SumPlan
import gscore.Unique
import gscore.Assemble

/-!
A closed expression for the original value sum. The final command
emits four entries, but exactly its first two belong to this sum.
-/
namespace Check295.Exact
open Bell295 Bell295.Writer Bell295.ExactSum
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 30000000

def code := (plan 3420 initial).getD (initial,[])

def FinalPair (s : Control) :=
  let z := 2*s.b+s.a+4
  let v := s.front.headD 0
  s.n = 1199 ∧ s.x = 1 ∧ s.front ≠ [] ∧ z+1 ≤ v ∧ v+2 ≤ 2*z

instance (s : Control) : Decidable (FinalPair s) := by
  unfold FinalPair
  infer_instance

/-- The input to this check never contains a doubly exponential value.
The commands are checked without evaluating the expression they encode. -/
theorem program_checked :
    (plan 3420 initial).isSome = true ∧
    count code.2 + 2 = hitIndex - 3072 ∧ FinalPair code.1 := by decide +kernel

/-- A finite, explicit term in the natural numbers. `eval` uses shifts
and affine transformations on a list of exactly 3,420 commands. -/
def totalFor (p : Control × List Packet) : Nat :=
  let y := eval p.2 baseSum
  seed.Q.sum + warmOutputs.sum + (y.2 + (3*y.1-p.1.b-1))

def originalTotal : Nat := totalFor code

private theorem finish_packet {s : Control} {Q : List Nat}
    (aligned : Aligned s Q) (good : FinalPair s) :
    ∃ X Y t, Writes ⟨s.n,Q,s.x⟩ (X++Y) t ∧ X.length = 2 ∧ Y.length = 2 ∧
      X.sum = 3*Q.sum-s.b-1 := by
  rcases s with ⟨n,a,b,x,p,front⟩
  simp only [Aligned] at aligned
  obtain ⟨hn,rfl,rfl,tail,rfl⟩ := aligned
  cases front with
  | nil => exact False.elim (good.2.2.1 rfl)
  | cons v vs =>
    simp only [FinalPair,List.headD_cons,←nextZ hn] at good
    obtain ⟨_,rfl,_,lo,hi⟩ := good
    refine ⟨[enter1 v (vs++tail),enter2 n v (vs++tail)],
      [exit2 n v (vs++tail),return2 n v (vs++tail)],_,
      writeOne (.large n v _ hn lo hi),rfl,rfl,?_⟩
    have inc : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
    simp only [List.cons_append,List.sum_cons,List.sum_nil,enter2,enter1]
    omega

theorem aligned_start : Aligned initial anchored.Q := by
  refine ⟨by decide,by decide,by decide,[],?_⟩
  exact (List.append_nil _).symm

private theorem sum_outputs {E X R : List Nat} {b : Nat} {y : Nat × Nat}
    (sums : y = (R.sum,E.sum)) (sx : X.sum = 3*R.sum-b-1) :
    (seed.Q ++ warmOutputs ++ (E++X)).sum =
      seed.Q.sum + warmOutputs.sum + (y.2 + (3*y.1-b-1)) := by
  simp only [raw_sum_append,sums,sx]

private theorem prefix_for {k : Nat} {p : Control × List Packet}
    (ok : plan k initial = some p) (size : count p.2 + 2 = hitIndex-3072)
    (end_ok : FinalPair p.1) :
    ∃ X Y u, Writes anchored (X++Y) u ∧ X.length = hitIndex-3072 ∧ Y.length = 2 ∧
      (seed.Q ++ warmOutputs ++ X).sum = totalFor p := by
  rcases p with ⟨s,ps⟩
  obtain ⟨E,R,path,len,sums,aligned⟩ := plan_ok aligned_start ok
  obtain ⟨X,Y,u,finish,lx,ly,sx⟩ := finish_packet aligned end_ok
  have whole := path.trans finish
  rw [← List.append_assoc] at whole
  refine ⟨_,_,u,whole,?_,ly,?_⟩
  · rw [List.length_append,len,lx]
    exact size
  · rw [anchor_sum] at sums
    exact sum_outputs sums sx

theorem exact_original_prefix :
    ∃ X Y u, Writes anchored (X++Y) u ∧ X.length = hitIndex-3072 ∧ Y.length = 2 ∧
      (seed.Q ++ warmOutputs ++ X).sum = originalTotal :=
  prefix_for (p:=code) (some_getD (initial,[]) program_checked.1)
    program_checked.2.1 program_checked.2.2

/-- Determinism transfers the compressed expression to the gate witness. -/
theorem Witness.total {s : Queue} {E past vs : List Nat} (h : Witness s E past vs) :
    past.sum = originalTotal := by
  obtain ⟨X,Y,t,left,lx,ly,total⟩ := exact_original_prefix
  obtain ⟨v,w,F,_,_,right,_⟩ := h.split
  rw [List.append_assoc] at right
  have len := (matches_size h.marks).1
  rw [lead_count] at len
  have short : Y.length ≤ ([v,w]++F).length := by
    rw [List.length_append,ly]
    change 2 ≤ 2 + F.length
    omega
  have eq := writes_agree left right (lx.trans len.symm) short
  rw [h.prior,←eq,total]

#print axioms Witness.total
end Check295.Exact
