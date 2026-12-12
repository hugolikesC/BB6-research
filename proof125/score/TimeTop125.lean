import score.Clock125
import score.ClockComparison
import score.Front125
import score.TimeHead125
import gtime.Telescope

/-!
The last live queue simultaneously controls the time and score. The
head entry at the gate is bounded from the exact consumed history by
Writes.front_bound. Neither the internal producer cursor nor the last
batch needs to be replayed here.
-/
namespace Check295.Scale125
open Bell295 Bell295.Writer Bell295.Clock Bell295.Leading125 Bell295.Aging
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 70000

def reserve (r : Nat) : Nat := 2^(r+10)

private theorem startup125 {M X t : Nat} (h : 1 ≤ M) :
    Gap (err M X) (3*(182882+t)) (3*t+Clock.potential 91) := by
  have pos : 1 ≤ M*(X+M) := Nat.mul_pos h (by omega)
  have a := Nat.mul_le_mul_left (2^100) pos
  unfold Gap err Clock.potential
  omega

private theorem elapsed125 {s : Queue} {E pre : List Nat} {R : Nat}
    (w : Writes seed125 E s) (g : Gate s)
    (hist : seed125.Q ++ E = (seed125.Q ++ pre) ++ s.Q)
    (big : 2^100 ≤ R) (space : 320*fib (s.n+4)+100 ≤ R) :
    Gap ((R^4)^3*(s.Q.sum+R^4)) (3*clockAt s.n) (terminal s.Q.sum) := by
  obtain ⟨_,path⟩ := w.weighted
  obtain ⟨ledger,_,len⟩ := path.general_terminal g hist
  change s.Q.length+(seed125.Q++pre).length=4+E.length at len
  have wide : 512 ≤ R := by omega
  have le := in_fourth wide
  have a : Clock.Fits R s := by
    obtain ⟨_,_,eq,_,_⟩ := g
    have hx : s.x = 1 := congrArg Queue.x eq
    have f : fibB (s.n+1)+2=fib (s.n+4) := B_fib (s.n+1)
    exact ⟨wide,by unfold register; omega,by omega⟩
  have front := w.front_bound g hist
  have all := time_balance w Variants.valid125 g a (by omega) (k:=fib (s.n+4)) (by omega)
  have started := (startup125 (M:=R^4) (X:=s.Q.sum) (by omega)).join all
  apply started.widen
  rw [Nat.add_comm,← Nat.succ_mul]
  exact cap (by omega) (by omega)

private theorem combine {s t u : Queue} {L R : List Nat} {i j : Nat}
    (a : Weighted s L t i) (b : Weighted t R u j) :
    Weighted s (L ++ R) u (i+j) := by
  induction a with
  | done => simpa using b
  | next h _ ih =>
    rw [List.append_assoc,Nat.add_assoc]
    exact .next h (ih b)

private theorem stretch {r : Nat} (hr : 30714 ≤ r) :
    2*((r+10)*12+30716+30708)+24 ≤ 2^r := by
  induction hr with
  | refl => decide +kernel
  | step _ ih =>
    rw [Nat.pow_succ]
    omega

private theorem room {s : Queue} {L : List Nat} {r u w : Nat}
    (hr : 30714 ≤ r) (ratio : Ratios125 s L r u)
    (bill : 2*w+s.n+4*L.length+37+3*L.sum=3*fib (s.n+4)) :
    2^100 ≤ reserve r ∧ 320*fib (s.n+4)+100 ≤ reserve r ∧
    2^r < 2*w+24 ∧ 2*w+24 < 2^(r+1) := by
  unfold Ratios125 Ratios at ratio
  unfold reserve
  rw [Nat.pow_add 2 r 10,Nat.pow_succ 2 r]
  have ready : 2^100 ≤ (2:Nat)^r := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem small {r p : Nat} (hr : 30714 ≤ r)
    (enough : 2^r < 2*(30708+p)+24) :
    ((reserve r)^4)^3*2^30716 ≤ 2^p ∧ (reserve r)^4 ≤ 2^p := by
  have a := stretch hr
  unfold reserve
  constructor
  · rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

structure TimeData (T r w : Nat) : Prop where
  high : TimeTop T (2*w+24)
  scale : IsLength (2*w+24) (r+1)
  lower : 2^(2^r) ≤ T
  upper : T < 2^(2^(r+1))

private theorem timed_bounds {T r w : Nat} (top : TimeTop T (2*w+24))
    (lower : 2^r < 2*w+24) (upper : 2*w+24 < 2^(r+1)) : TimeData T r w := by
  refine ⟨top,⟨by omega,by rw [Nat.add_sub_cancel]; omega,upper⟩,?_,?_⟩
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) top.1.2.1
  · exact Nat.lt_of_lt_of_le top.1.2.2 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt upper))

private theorem apply_trace {s : Queue} {vs E : List Nat} {r u : Nat}
    (path : Writes seed125 E s) (gate : Gate s)
    (hist : seed125.Q ++ E = (seed125.Q ++ warmOutputs ++ vs) ++ s.Q)
    (hr : 30714 ≤ r) (ratio : Ratios125 s (seed125.Q ++ warmOutputs ++ vs) r u) :
    let L := seed125.Q ++ warmOutputs ++ vs
    TimeData (clockAt s.n) r (weightAt s.n L.length L.sum) ∧
      Quadratic (r+10) (clockAt s.n) (queueScore s) := by
  obtain ⟨p,tail⟩ := (post_anchor path hist).weighted
  have win := (checkpoint_window.trace tail).sum
  have all := combine checkpoint_weight tail
  have eq : E=warmOutputs++(vs++s.Q) := by
    simp only [List.append_assoc] at hist
    exact tail_eq hist
  rw [← eq] at all
  obtain ⟨value,len,bill⟩ := terminal_weight all gate hist
  obtain ⟨big,space,lower,upper⟩ := room hr ratio bill
  rw [List.append_assoc seed125.Q warmOutputs vs] at hist
  have gap := elapsed125 path gate hist big space
  obtain ⟨tiny,fit⟩ := small hr lower
  have result := timed_bounds (top_time tiny fit gap win.1 win.2) lower upper
  rw [value] at result
  have pos : 1 ≤ baseSum-radius := by decide +kernel
  have mass : (reserve r)^4 ≤ s.Q.sum := by
    have a := Nat.mul_le_mul_left (2^p) pos
    rw [Nat.mul_one] at a
    exact Nat.le_trans fit (Nat.le_trans a win.1)
  unfold reserve at space mass gap
  exact ⟨result,quadratic (K:=r+10) gate (path.valid Variants.valid125)
    (by omega) (by omega) (by omega) mass gap⟩

open Check295.Pieces

def TimeFacts := TimeData exactTime (hitExponent+30714) totalPower

theorem measured_time : TimeFacts ∧
    Quadratic (hitExponent+30714+10) exactTime exactScore := by
  obtain ⟨E,s,vs,ms,path,gate,hist,lvl,cnt,m⟩ := terminal_witness
  have size : (seed125.Q ++ warmOutputs ++ vs).length = hitCount+20482 := by
    rw [List.length_append,List.length_append,anchor_facts.2.2.2.2,← cnt]
    change 4+20480+vs.length = vs.length+2+20482
    omega
  have total := beforePairs.value ⟨rfl,rfl,rfl,rfl⟩ beginning path hist cnt
  have data := apply_trace path gate hist
    (Nat.le_add_left 30714 hitExponent) (ratios lvl cnt m)
  have eq := ScanScore.exact_value path gate hist
  dsimp only at data
  rw [← eq,lvl,size,total] at data
  exact data

#print axioms measured_time
end Check295.Scale125
