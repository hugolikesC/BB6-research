import score.Numeric125
import score.Read125
import jumps.AllBands295
import Compare295

/-!
Recover the terminal queue, including the entries appended after the
checked producer prefix. The old front, the exact cursor and the complete
flow are supplied by the finite kernel replay.
-/
namespace Check295.Scale125
open Bell295 Bell295.Writer Check295.Pieces
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 40000

def Witness : Prop :=
  ∃ E z vs ms, Writes seed125 E z ∧ Gate z ∧
    seed125.Q ++ E = (seed125.Q ++ warmOutputs ++ vs) ++ z.Q ∧
    z.n = hitLevel ∧ vs.length+2 = hitCount ∧ Matches q margin 0 ms vs hitExponent

theorem witness_of_ending {p z : Point} {old : List Nat}
    (init : p.s.n = 18 ∧ p.s.x = 8850 ∧ p.i = 0 ∧ p.s.front = [])
    (beginning : Represents baseSum 0 (fill p.s old) anchor.cfg.Q)
    (first : p.r = .more start) (len : old.length = 8615)
    (last : z.i = hitCount ∧ z.s.n = 18614 ∧ z.s.front.length = 1)
    (path : Ending p z old) : Witness := by
  have front : (fill p.s old).front.length=8615 := by
    simp only [fill,init.2.2.2,List.nil_append,len]
  obtain ⟨a,flow,num,bits,trace⟩ :=
    path.exact init.2.2.1 last.1 init.1 last.2.1 front last.2.2
  rw [first] at trace
  obtain ⟨k,prod⟩ := flow.produces
  obtain ⟨vs,u,e,w,m⟩ := produce_sound beginning prod
  change Writes ⟨p.s.n,anchor.cfg.Q,p.s.x⟩ vs u at w
  rw [init.1,init.2.1] at w
  have written := concat setup.1 w
  obtain ⟨E,s,past,proof⟩ := queue_at_hit comparison windows written m num bits trace
  exact ⟨E,s,past,expand a,proof⟩

theorem witness_score (w : Witness) :
    ∃ n d k, Variants.First Variants.tab125 n ∧
      ReachesIn (Variants.jump Variants.tab125) n blank d ∧ d.q = .Z ∧
      HasScore d k ∧ k ≤ n ∧ BinaryScale k (hitExponent+30714) ∧
      2^(2^(10^3890)) < k := by
  obtain ⟨E,s,vs,ms,path,gate,hist,lvl,cnt,m⟩ := w
  obtain ⟨n,d,h⟩ := raw_score path gate hist lvl cnt m
  exact ⟨n,d,queueScore s,h⟩

#print axioms witness_of_ending
#print axioms witness_score
end Check295.Scale125
