import score.Assemble125
import score.DecimalCert125
import score.Leading125

/-!
All score assertions concern the same raw terminal computation. The sum
D in the length formula is the sum of the consumed original values.
-/
namespace Check295.Scale125
open Bell295 Bell295.Writer Bell295.Leading125
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 40000

def Detailed : Prop :=
  ∃ n d s E vs,
    let past := seed125.Q ++ warmOutputs ++ vs
    let w := weightAt hitLevel (hitCount+20482) past.sum
    Variants.First Variants.tab125 n ∧
    ReachesIn (Variants.jump Variants.tab125) n blank d ∧ d.q = .Z ∧
    HasScore d (queueScore s) ∧ queueScore s ≤ n ∧
    BinaryScale (queueScore s) (hitExponent+30714) ∧
    DecimalScale (queueScore s) decimalLength ∧
    2^(2^(10^3890)) < queueScore s ∧
    Weighted seed125 E s w ∧ Gate s ∧ s.n = hitLevel ∧
    seed125.Q ++ E = past ++ s.Q ∧ past.length = hitCount+20482 ∧
    HasTop (queueScore s) (w+11)

theorem details (witness : Witness) : Detailed := by
  obtain ⟨E,s,vs,ms,path,gate,hist,lvl,cnt,m⟩ := witness
  have len : (seed125.Q ++ warmOutputs ++ vs).length = hitCount+20482 := by
    rw [List.length_append,List.length_append,anchor_facts.2.2.2.2,← cnt]
    change 4+20480+vs.length = vs.length+2+20482
    omega
  obtain ⟨n,d,first,raw,z,score,le,scale,lower⟩ := raw_score path gate hist lvl cnt m
  have dec := decimal path gate hist lvl cnt m scale
  have top := terminal_top path gate hist
  dsimp only at top
  rw [lvl,len] at top
  exact ⟨n,d,s,E,vs,first,raw,z,score,le,scale,dec,lower,
    top.1,gate,lvl,hist,len,top.2.1⟩

#print axioms details
end Check295.Scale125
