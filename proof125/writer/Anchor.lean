import warm.Reader295
import writer.Definitions

/-! Numerical evidence checked by the kernel, keeping the oversized
undecompressed tape out of all evaluations. -/
namespace Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 500000
set_option maxHeartbeats 300000000

theorem some_getD {α : Type} {o : Option α} (d : α) (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o
  · contradiction
  · rfl

theorem anchor_facts :
    (warm 10252).isSome = true ∧ anchor.n = 18 ∧ anchor.x = 8850 ∧
    anchor.q = baseSum ∧ warmOutputs.length = 20480 := Bell295.warm_anchor

theorem setup :
    Writes seed125 warmOutputs ⟨18,anchor.cfg.Q,8850⟩ ∧
      anchor.cfg.Q.sum = baseSum := by
  obtain ⟨hs,hn,hx,hq,_⟩ := anchor_facts
  have ha : Warm.good anchor := warm_good (some_getD Warm.start hs)
  obtain ⟨path,sum⟩ := ha
  change Writes seed125 warmOutputs ⟨anchor.n,anchor.cfg.Q,anchor.x⟩ at path
  rw [hn,hx] at path
  exact ⟨path,sum.symm.trans hq⟩

#print axioms setup
end Bell295.Writer
