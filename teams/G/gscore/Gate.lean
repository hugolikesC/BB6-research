import gscore.Assemble
import gscore.Replay

namespace Check295.Exact
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem witnessed : ∃ s E past vs, Witness s E past vs := exact_gate_of follows

theorem exact_gate :
    ∃ s E past vs, Writes seed E s ∧ Gate s ∧ seed.Q ++ E = past ++ s.Q ∧
      s.n = hitLevel ∧ past.length = hitIndex + 4 ∧
      past = seed.Q ++ warmOutputs ++ vs ∧
      Matches baseSum margin 0 (expand leadIn) vs hitExponent := by
  obtain ⟨s,E,past,vs,h⟩ := witnessed
  exact ⟨s,E,past,vs,h.written,h.gate,h.history,h.level,h.length,h.prior,h.marks⟩

#print axioms witnessed
#print axioms exact_gate
end Check295.Exact
