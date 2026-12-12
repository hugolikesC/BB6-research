import writer.Definitions

/-! Numerical evidence checked by the kernel, keeping the oversized
undecompressed tape out of all evaluations. -/
namespace Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem some_getD {α : Type} {o : Option α} (d : α) (h : o.isSome = true) :
    o = some (o.getD d) := by
  cases o
  · contradiction
  · rfl

theorem anchor_facts :
    (warm 1546).isSome = true ∧ anchor.n = 14 ∧ anchor.x = 1272 ∧
    anchor.q = baseSum ∧ warmOutputs.length = 3072 := by decide +kernel

theorem setup :
    Writes seed warmOutputs ⟨14,anchor.cfg.Q,1272⟩ ∧
      anchor.cfg.Q.sum = baseSum := by
  obtain ⟨hs,hn,hx,hq,_⟩ := anchor_facts
  have ha : Warm.good anchor := warm_good (some_getD Warm.start hs)
  obtain ⟨path,sum⟩ := ha
  change Writes seed warmOutputs ⟨anchor.n,anchor.cfg.Q,anchor.x⟩ at path
  rw [hn,hx] at path
  exact ⟨path,sum.symm.trans hq⟩

theorem all_records_checked : (produce 3421 initial).isSome = true := by decide +kernel

theorem produced_runs : produce 3421 initial = some runs :=
  some_getD [] all_records_checked

end Bell295.Writer
