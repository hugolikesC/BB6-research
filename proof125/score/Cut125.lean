import score.FlowBits125
import jumps.Start295

/-!
Check the exact cursor before the last two singleton batches. The last
producer row is kept whole, including both unread outputs. The endpoint
of every earlier batch is inherited from the ordinary certificate.
-/
namespace Check295.Scale125
open Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 2000000

def finalTwo : List Batch := [.one 3 1,.one 1 1]

theorem phase_one (n : Nat) :
    Bell295.phase n 1 = (n+3*((2+n/3)%2))%6 := by
  have lo := Bell295.height_lower n
  have par := Bell295.height_parity n
  have h : (Bell295.height n - 1)%2 = (2+n/3)%2 := by omega
  unfold Bell295.phase Bell295.parity
  rw [h]

theorem cursor_hits : hit 3 1 (phase hitLevel hitExponent) := by decide +kernel

theorem count_bound : 48586 + 7*hitCount + 100 ≤ H := by decide +kernel

theorem margin_bound : margin ≤ H := by decide +kernel

end Check295.Scale125

namespace Check295.Pieces
open Bell295.Writer Check295.Scale125
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 2000000

def Ending (p q : Point) (old : List Nat) : Prop :=
  ∃ a, Flow (fill p.s old) q.s (a ++ finalTwo) ∧
    p.i + countMarks (a ++ finalTwo) = q.i ∧
    replay a p.r = .more (cursor hitLevel 1 hitExponent)

theorem Piece.ending {p q r : Point} {a b : List Nat}
    (left : Piece p q a) (right : Ending q r b) : Ending p r (a++b) := by
  obtain ⟨xs,f,c,g⟩ := left
  obtain ⟨ys,i,d,j⟩ := right
  refine ⟨xs++ys,?_,?_,?_⟩
  · rw [List.append_assoc,← fill_add]
    exact (f.fillMore b).trans i
  · rw [List.append_assoc,countMarks_append,← Nat.add_assoc,c,d]
  · rw [replay_cat,g,j]

def checkEnding (k : Nat) (p q : Point) (old : List Nat) (endpt : Cursor) : Bool :=
  match drive k (fill p.s old) with
  | none => false
  | some (t,a) =>
    let before := a.take (a.length-2)
    decide (t=q.s ∧ p.i+countMarks a=q.i ∧ a=before++finalTwo ∧
      replay before p.r = .more endpt)

theorem checked_ending (k : Nat) {p q : Point} {old : List Nat}
    (h : checkEnding k p q old (cursor hitLevel 1 hitExponent) = true) :
    Ending p q old := by
  unfold checkEnding at h
  split at h
  · contradiction
  next t a path =>
    obtain ⟨finish,cnt,cut,read⟩ := of_decide_eq_true h
    subst t
    exact ⟨a.take (a.length-2),by rw [← cut]; exact drive_ok path,
      by rw [← cut]; exact cnt,read⟩

theorem Ending.exact {p q : Point} {old : List Nat} (h : Ending p q old)
    (origin : p.i=0) (finish : q.i=hitCount)
    (n₀ : p.s.n=18) (n₁ : q.s.n=18614)
    (f₀ : (fill p.s old).front.length=8615) (f₁ : q.s.front.length=1) :
    ∃ a, Flow (fill p.s old) q.s (a ++ finalTwo) ∧
      (expand a).length + 2 = hitCount ∧ sumBits (expand a) = hitExponent ∧
      replay a p.r = .more (cursor hitLevel 1 hitExponent) := by
  obtain ⟨a,flow,cnt,read⟩ := h
  rw [origin,Nat.zero_add,finish] at cnt
  have bits := flow_exponent flow n₀ n₁ f₀ f₁ cnt
  rw [countBits_append] at bits
  rw [countMarks_append] at cnt
  refine ⟨a,flow,?_,?_,read⟩
  · rw [expand_length]
    exact cnt
  · rw [expand_bits]
    exact Nat.add_right_cancel (show countBits a + 4 = hitExponent+4 from bits)

#print axioms checked_ending
#print axioms Ending.exact
end Check295.Pieces
