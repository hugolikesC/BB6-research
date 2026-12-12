import score.Exact125
import gtime.Time

/-!
The first 52,581 moves give a three-entry queue. The following advance
takes 130,301 moves. It is valid in the raw system before the four-entry
lower bound needed for all subsequent queue steps is available.
-/
namespace Check295.Scale125
open Bell295 Bell295.Writer Bell295.ScanScore Bell295.Clock
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem start_cost :
    ReachesIn tm 182882 (Variants.startIn .C) (queueEncode seed125) := by
  have p := (timed_up_raw 1 [26,12,4] 8 (by decide)
    (by simp [AllPos]) (by decide)).2
  rw [show upFee 1 [26,12,4] 8 = 130301 by decide +kernel] at p
  change ReachesIn tm 130301 (queueEncode Variants.early125) (queueEncode seed125) at p
  have run := Variants.seeded125_early.trans p
  rw [show 52581+130301=182882 by decide] at run
  exact run

def clockAt (n : Nat) := 182882 + elapsed (fib (n+4)) seed125
def exactTime := clockAt hitLevel

private theorem timed {s : Queue} {E past : List Nat}
    (path : Writes seed125 E s) (g : Gate s)
    (hist : seed125.Q++E=past++s.Q) : Variants.First Variants.tab125 (clockAt s.n) := by
  obtain ⟨d,r,z⟩ := trace_time path Variants.valid125 g (enough path g hist)
  exact Variants.matched125.pull (start_cost.trans r) z

theorem first_halt_clock : Variants.First Variants.tab125 exactTime := by
  obtain ⟨E,s,vs,ms,w,g,hist,lvl,_,_⟩ := Pieces.terminal_witness
  have h := timed w g hist
  exact Eq.mp (congrArg (fun i => Variants.First Variants.tab125 (clockAt i)) lvl) h

private theorem unique {n m : Nat} (a : Variants.First Variants.tab125 n)
    (b : Variants.First Variants.tab125 m) : n=m := by
  obtain ⟨⟨d,r,z⟩,s⟩ := a
  obtain ⟨⟨e,p,y⟩,t⟩ := b
  have left : ¬ n<m := fun h => t n h d r z
  have right : ¬ m<n := fun h => s m h e p y
  omega

theorem timed_digits : Recorded exactTime := by
  obtain ⟨n,h⟩ := exact_ones125
  exact Eq.mp (congrArg Recorded (unique h.1 first_halt_clock)) h

#print axioms first_halt_clock
#print axioms timed_digits
end Check295.Scale125
