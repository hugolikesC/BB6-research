import gtime.Time
import gscore.Gate

/-!
Duration expressed on the finite arithmetic queue. Fibonacci fuel follows
from the terminal ledger. The recursion stops at the gate, so an upper
bound on the number of completed rows suffices.
-/
namespace Check295.Exact
open Bell295 Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 1400000

def clockAt (n : Nat) := 53561 + elapsed (fib (n+4)) seed
def exactTime := clockAt hitLevel

theorem billed {s : Queue} {E past : List Nat} (w : Writes seed E s) (g : Gate s)
    (h : seed.Q ++ E = past ++ s.Q) : FirstHalt (clockAt s.n) := by
  obtain ⟨e,tr⟩ := w.weighted
  have enough := (tr.terminal g h).1
  exact first_halt_at w g (k:=fib (s.n+4)) (by omega)

theorem first_halt_clock : FirstHalt exactTime := by
  obtain ⟨s,E,past,vs,w⟩ := witnessed
  have h := billed w.written w.gate w.history
  rw [w.level] at h
  exact h

theorem first_unique {n m : Nat} (a : FirstHalt n) (b : FirstHalt m) : n = m := by
  obtain ⟨⟨c,p,z⟩,f⟩ := a
  obtain ⟨⟨d,q,y⟩,g⟩ := b
  have no1 : ¬ m<n := fun h => f m h d q y
  have no2 : ¬ n<m := fun h => g n h c p z
  omega

#print axioms first_halt_clock
end Check295.Exact
