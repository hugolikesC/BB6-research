import EvenData
import OddData

/-!
Drop-in lower branch of leapPair. Returning (0,s) requests the existing
one-pair fallback. No inference relies on the fuel limit being sufficient.
-/
namespace Check295.Jump
set_option autoImplicit false
set_option maxHeartbeats 600000

def proposal (u : Nat) (s : Cursor) (n : Nat) : Nat × Cursor :=
  if s.r < 6 ∧ 0 ≤ s.y ∧ s.y < 5*M then
    if u=0 ∧ 20 ≤ n then (n,jumpEven evenChart s n)
    else if u=1 ∧ (estimate oddTable s).t < n then (n,jumpOdd oddTable s n)
    else (0,s)
  else (0,s)

theorem proposal_ok (g : CompleteWindows) (u : Nat) (s : Cursor) (n : Nat) :
    (proposal u s n).1 ≤ n ∧ (proposal u s n).2 = walk u (proposal u s n).1 s := by
  unfold proposal
  split
  next h =>
    split
    next h0 =>
      obtain ⟨rfl,len⟩ := h0
      exact ⟨Nat.le_refl _,jumpEven_ok even_checked g h.1 h.2 len⟩
    split
    next h1 =>
      obtain ⟨rfl,len⟩ := h1
      exact ⟨Nat.le_refl _,jumpOdd_ok odd_checked h.1 h.2 len⟩
    exact ⟨Nat.zero_le _,rfl⟩
  exact ⟨Nat.zero_le _,rfl⟩

#print axioms proposal_ok
end Check295.Jump
