import gtime.Head
import gtime.Exact
import gtime.Telescope
import gscore.FullScore

/-!
The constants in the clock bound are fixed from the exact writer scale.
The terminal gate supplies a bound for its front entry, including the
case when that value exceeds the ordinary Fibonacci threshold.
-/
namespace Check295.Exact
open Bell295 Bell295.Clock Bell295.Writer Bell295.Aging
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 16384

def reserve (r : Nat) := 2^(r+4620)

private theorem room {r d v : Nat}
    (upper : 1000*d ≤ 1911*(baseSum*2^r))
    (front : v ≤ 7*((baseSum+margin)*2^r)) :
    2^100 ≤ reserve r ∧ 20*d+100 ≤ reserve r ∧ v ≤ reserve r := by
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  have pos : 1 ≤ (2:Nat)^r := Nat.pow_pos (by decide)
  have h := Nat.mul_le_mul_right (2^r) (show 40*baseSum+100 ≤ 2^4620 by decide +kernel)
  have k := Nat.mul_le_mul_right (2^r) (show 7*(baseSum+margin) ≤ 2^4620 by decide +kernel)
  rw [Nat.add_mul,Nat.mul_assoc 40] at h
  rw [Nat.mul_assoc 7] at k
  unfold reserve
  rw [Nat.pow_add,Nat.mul_comm (2^r)]
  exact ⟨by omega,Nat.le_trans front k⟩

private theorem first_unread {r v : Nat} (h : Covers baseSum margin r ⟨3,1⟩ v) :
    v ≤ 7*((baseSum+margin)*2^r) := h.2.2

private theorem same_scale {r d x : Nat} (he : x=baseSum)
    (h : 1000*d ≤ 1911*(x*2^r)) : 1000*d ≤ 1911*(baseSum*2^r) := by
  rw [he] at h
  exact h

def DurationWindow (n r X : Nat) : Prop :=
  let M := (reserve r)^4
  Gap (M^3*(X+M)) (3*clockAt n) (terminal X)

private theorem given_window {n r v a : Nat} {F E past : List Nat} {s : Queue}
    (shape : s = ⟨n,v::a::F,1⟩) (cover : Covers baseSum margin r ⟨3,1⟩ v)
    (fibHigh : 1000*fib (n+4) ≤ 1911*(baseSum*2^r))
    (run : Writes seed E s) (gate : Gate s) (hist : seed.Q ++ E = past ++ s.Q) :
    DurationWindow n r s.Q.sum := by
  obtain ⟨big,space,small⟩ := room fibHigh (first_unread cover)
  have front : s.Q.headD 0 ≤ reserve r := by rw [shape]; exact small
  have level : s.n=n := congrArg Queue.n shape
  rw [← level] at space
  have bound := elapsed_estimate run gate hist big space front
  rw [level] at bound
  exact bound

theorem Witness.time_gap {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    DurationWindow hitLevel hitExponent s.Q.sum := by
  obtain ⟨v,u,F,shape,_,_,cv,_⟩ := w.split
  exact given_window shape cv (same_scale (x:=q) rfl Scale295.fib_bound.2)
    w.written w.gate w.history

theorem Witness.sum_window {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    ∃ p, totalPower = 4598+p ∧ 2^p*(baseSum-radius) ≤ s.Q.sum ∧
      s.Q.sum ≤ 2^p*(baseSum+radius) := by
  obtain ⟨v,u,F,_,concat,tail,_⟩ := w.split
  obtain ⟨p,paths⟩ := tail.weighted
  have all := combine initial_weight paths
  rw [← concat] at all
  have eq := (terminal_power all w.gate w.history).1
  rw [w.level,w.length,w.total] at eq
  exact ⟨p,eq.symm,(initial_window.trace paths).sum⟩

private theorem stretch (r : Nat) : (r+4620)*12+4606+4608 ≤ 2^(r+4604) := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    rw [show r.succ+4604=r+4604+1 by omega,Nat.pow_succ]
    omega

theorem reserve_small {r g p : Nat} (h : IsLength (g+10) (r+4605)) (e : g=4598+p) :
    ((reserve r)^4)^3 * 2^4606 ≤ 2^p ∧ (reserve r)^4 ≤ 2^p := by
  have lower := h.2.1
  rw [show r+4605-1=r+4604 by omega] at lower
  have far := stretch r
  unfold reserve
  constructor
  · rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem locate {r g n X p : Nat} (h : IsLength (g+10) (r+4605)) (e : g=4598+p)
    (gap : DurationWindow n r X)
    (lo : 2^p*(baseSum-radius) ≤ X) (hi : X ≤ 2^p*(baseSum+radius)) :
    TimeTop (clockAt n) (2*g+22) := by
  obtain ⟨a,b⟩ := reserve_small h e
  rw [e]
  exact top_time a b gap lo hi

theorem Witness.time_top {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    TimeTop (clockAt hitLevel) (2*totalPower+22) := by
  obtain ⟨p,eq,lo,hi⟩ := w.sum_window
  have z : ScoreData (queueScore s) hitExponent totalPower := w.score
  exact locate z.scale eq w.time_gap lo hi

#print axioms Witness.time_gap
#print axioms Witness.time_top
end Check295.Exact
