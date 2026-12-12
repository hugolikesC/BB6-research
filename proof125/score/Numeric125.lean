import variants.Link
import score.Enclose295
import score.Data125
import writer.Anchor

/-!
The two final marks are outside the original prefix already consumed by the
gate. The four initial entries include the first emitted item of the shorter
three-entry presentation. The warm row computation therefore adds 20480.
-/
namespace Check295.Scale125
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

theorem position : LogWindow hitLevel hitExponent 461 462 := by
  unfold LogWindow
  decide +kernel

theorem fib_bound :
    1375*(q*2^hitExponent) ≤ 1000*fib (hitLevel+4) ∧
    1000*fib (hitLevel+4) ≤ 1380*(q*2^hitExponent) :=
  ratio_125 (by decide +kernel) (by decide +kernel) position

theorem ratios {s : Queue} {vs : List Nat} {ms : List Mark}
    (lvl : s.n = hitLevel) (cnt : vs.length+2 = hitCount)
    (m : Matches q margin 0 ms vs hitExponent) :
    Ratios125 s (seed125.Q ++ warmOutputs ++ vs) (hitExponent+30714) (q*2^hitExponent) := by
  have length : (seed125.Q ++ warmOutputs ++ vs).length = hitCount+20482 := by
    rw [List.length_append,List.length_append,anchor_facts.2.2.2.2,← cnt]
    change 4+20480+vs.length = vs.length+2+20482
    omega
  have enough : 2000*(warmOutputs.length+1) ≤ 2^26 := by
    rw [anchor_facts.2.2.2.2]
    decide +kernel
  exact anchored_ratios setup.1 setup.2 m (by decide +kernel) enough
    (by decide +kernel) lvl length fib_bound (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem score_bound {s : Queue} {vs E : List Nat} {ms : List Mark}
    (path : Writes seed125 E s) (gate : Gate s)
    (hist : seed125.Q ++ E = (seed125.Q ++ warmOutputs ++ vs) ++ s.Q)
    (lvl : s.n = hitLevel) (cnt : vs.length+2 = hitCount)
    (m : Matches q margin 0 ms vs hitExponent) :
    ∃ n d, ReachesIn tm n (queueEncode seed125) d ∧ d.q = .Z ∧
      HasScore d (queueScore s) ∧ BinaryScale (queueScore s) (hitExponent+30714) ∧
      2^(2^(10^3890)) < queueScore s := by
  obtain ⟨n,d,trace,z,score,scale⟩ := magnitude125 path gate hist (ratios lvl cnt m)
  have tower := scale.double_lower (a:=10^3890) (by decide +kernel) (by decide +kernel)
  exact ⟨n,d,trace,z,score,scale,tower⟩

#print axioms score_bound
#print axioms ratios
end Check295.Scale125

namespace Bell295.Variants
set_option autoImplicit false

/-- A reflected run has the same number of marked cells in each symmetric
window. In particular this transfers the exact final score to the original
machine, including the last transition into Z. -/
theorem Match.pull_scored {p : State → State} {f : Tab} (h : Match p f)
    {n k : Nat} {d : Conf} (path : ReachesIn tm n (startIn (p .A)) d)
    (halt : d.q = .Z) (score : HasScore d k) :
    First f n ∧ k ≤ n ∧
      ∃ c, ReachesIn (jump f) n blank c ∧ c.q = .Z ∧ HasScore c k := by
  have first := h.pull path halt
  obtain ⟨c,trace,z⟩ := first.1
  have eq : flip p c = d := by
    have run : ReachesIn tm n (flip p blank) d := path
    unfold ReachesIn at run trace
    rw [h.run,trace] at run
    exact Option.some.inj run
  obtain ⟨r,count⟩ := score
  have le : k ≤ n := by
    have empty (i : Nat) : marks black i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change 0 + marks black i = 0
        rw [ih,Nat.zero_add]
    have upper := path.window_le r
    have endCount : window d r = k := (count r (Nat.le_refl _)).1
    have initial : window (startIn (p .A)) (r+n) = 0 := by
      change marks black (r+n) + 0 + marks black (r+n) = 0
      rw [empty]
    rw [endCount,initial,Nat.zero_add] at upper
    exact upper
  refine ⟨first,le,c,trace,z,r,?_⟩
  intro i lo
  have checked := count i lo
  rw [← eq] at checked
  simp only [flip] at checked
  exact ⟨by omega,checked.2.2,checked.2.1⟩

end Bell295.Variants

namespace Check295.Scale125
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

theorem raw_score {s : Queue} {vs E : List Nat} {ms : List Mark}
    (path : Writes seed125 E s) (gate : Gate s)
    (hist : seed125.Q ++ E = (seed125.Q ++ warmOutputs ++ vs) ++ s.Q)
    (lvl : s.n = hitLevel) (cnt : vs.length+2 = hitCount)
    (m : Matches q margin 0 ms vs hitExponent) :
    ∃ n d, Variants.First Variants.tab125 n ∧
      ReachesIn (Variants.jump Variants.tab125) n blank d ∧ d.q = .Z ∧
      HasScore d (queueScore s) ∧ queueScore s ≤ n ∧
      BinaryScale (queueScore s) (hitExponent+30714) ∧
      2^(2^(10^3890)) < queueScore s := by
  obtain ⟨j,_,init⟩ := Variants.seeded125
  obtain ⟨k,d,rest,z,sc,scale,large⟩ := score_bound path gate hist lvl cnt m
  obtain ⟨first,le,c,trace,hc,score⟩ :=
    Variants.matched125.pull_scored (init.trans rest) z sc
  exact ⟨j+k,c,first,trace,hc,score,le,scale,large⟩

#print axioms raw_score
end Check295.Scale125
