import score.LowTail125
import score.Formula125
import score.LowCheck125
import score.Details125

/-!
Numerical consequences of the terminal residues. The same trajectory
supplies the leading digits, the two scale certificates, and all the
low bits.
-/
namespace Check295.Scale125
open Bell295 Bell295.Writer Bell295.ExactSum Bell295.Leading125 Bell295.Low125
open Check295.Pieces
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 40000

private theorem cancel49 {x y : Nat} (h : EqM baseMod (49*x) (49*y)) :
    EqM baseMod x y := by
  have a := (EqM.self baseMod inv49).mul h
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at a
  have l := inverse.mul (EqM.self _ x)
  have r := inverse.mul (EqM.self _ y)
  rw [Nat.one_mul] at l r
  exact l.symm.trans (a.trans r)

def LowFacts (score w D : Nat) : Prop :=
  score % 2^3072 = scoreLow ∧ w % 2^3071 = weightLow ∧
    D % 2^3072 = (inv49*massLow) % 2^3072

theorem low_facts {s : Queue} {E past : List Nat} {w r z : Nat}
    (path : Weighted seed125 E s w) (gate : Gate s)
    (hist : seed125.Q ++ E = past ++ s.Q)
    (m : Past past 1024 lastLabel) (len : past.length = hitCount+20482)
    (lvl : s.n = hitLevel) (scale : Ratios125 s past r z) :
    LowFacts (queueScore s) w past.sum := by
  have mass : EqM baseMod massLow (49*past.sum) := by
    have h := m.mass_eq
    rw [len] at h
    exact (mass_check.trans h.symm).cancel (by decide +kernel)
  have last := m.residue path.writes gate hist (by rw [len]; decide +kernel) scale
  obtain ⟨_,length,cost⟩ := terminal_weight path gate hist
  have sc := score_eq (L:=past.length) (D:=past.sum) gate last length
  have wt := weight_eq (s:=s) (k:=1024) (L:=past.length) (D:=past.sum) cost
  rw [len,lvl] at sc wt
  obtain ⟨a,b⟩ := fib_checked
  refine ⟨?_,?_,?_⟩
  · have v := ((mass.add (EqM.self _ (98*(hitCount+20482)))).add ((EqM.self _ 336).mul b)).add
      ((EqM.self _ 322).mul a)
    have h := ((EqM.self _ (49*queueScore s)).add v).trans (sc.trans score_check.symm)
    have same := cancel49 (h.cancel (by decide +kernel))
    unfold EqM at same
    rw [Nat.mod_eq_of_lt low_bounds.1] at same
    exact same
  · have u := (EqM.self baseMod (49*hitLevel+196*(hitCount+20482)+1813)).add
      ((EqM.self _ 3).mul mass)
    have v := (EqM.self _ 147).mul (((EqM.self _ 2).mul b).add a)
    have h := ((EqM.self _ (49*(2*w))).add u).trans
      (wt.trans (v.symm.trans weight_check.symm))
    have same := cancel49 (h.cancel (by decide +kernel))
    change (2*w)%(2*2^3071) = (2*weightLow)%(2*2^3071) at same
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt low_bounds.2] at same
    omega
  · have h := (EqM.self baseMod inv49).mul mass
    rw [← Nat.mul_assoc inv49 49 past.sum] at h
    have inv := inverse.mul (EqM.self _ past.sum)
    rw [Nat.one_mul] at inv
    exact (h.trans inv).symm

def ScoreDigits (D : Nat) : Prop :=
  ∃ n d s E, ∃ past : List Nat,
    let w := weightAt hitLevel (hitCount+20482) D
    Variants.First Variants.tab125 n ∧
    ReachesIn (Variants.jump Variants.tab125) n blank d ∧ d.q = .Z ∧
    HasScore d (queueScore s) ∧ queueScore s ≤ n ∧
    BinaryScale (queueScore s) (hitExponent+30714) ∧
    DecimalScale (queueScore s) decimalLength ∧
    2^(2^(10^3890)) < queueScore s ∧
    Weighted seed125 E s w ∧ Gate s ∧ s.n = hitLevel ∧
    seed125.Q ++ E = past ++ s.Q ∧ past.length = hitCount+20482 ∧
    past.sum = D ∧ HasTop (queueScore s) (w+11) ∧ LowFacts (queueScore s) w D

theorem digits {p : Point} {old : List Nat}
    (hint : BeforePairs p old hitCount 1024 lastLabel)
    (init : p.s.n=18 ∧ p.s.x=8850 ∧ p.i=0 ∧ p.s.front=[])
    (beginning : Represents baseSum 0 (fill p.s old) anchor.cfg.Q)
    (len : old.length=8615) (witness : Witness) :
    ScoreDigits (consumedSum (fill p.s old) hitCount) := by
  obtain ⟨E,s,vs,ms,path,gate,hist,lvl,cnt,m⟩ := witness
  have size : (seed125.Q ++ warmOutputs ++ vs).length = hitCount+20482 := by
    rw [List.length_append,List.length_append,anchor_facts.2.2.2.2,← cnt]
    change 4+20480+vs.length = vs.length+2+20482
    omega
  have total := hint.value init beginning path hist cnt
  have mass := hint.mass init beginning len path hist cnt
  obtain ⟨n,d,first,raw,z,score,le,scale,lower⟩ := raw_score path gate hist lvl cnt m
  have dec := decimal path gate hist lvl cnt m scale
  have top := terminal_top path gate hist
  dsimp only at top
  rw [lvl,size] at top
  have low := low_facts top.1 gate hist mass size lvl (ratios lvl cnt m)
  rw [total] at low top
  exact ⟨n,d,s,E,seed125.Q++warmOutputs++vs,first,raw,z,score,le,scale,dec,lower,
    top.1,gate,lvl,hist,size,total,top.2.1,low⟩

#print axioms low_facts
#print axioms digits
end Check295.Scale125
