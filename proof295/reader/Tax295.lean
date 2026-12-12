import reader.Read295

/-! Compress the parity and level residue into one six-valued state. -/
namespace Bell295
set_option autoImplicit false

def phase (n t : Nat) := (n+3*parity n t)%6
def tax (i : Nat) := if i<2 then 1 else if i=2 then 2 else 0

theorem tax_delay {m p : Nat} (hp : p < 2) :
    delay m p = tax ((m+3*p)%6) := by
  unfold delay tax
  repeat' first | split | omega

theorem phase_step (n t v m k d : Nat) (mk : m=n+k) :
    (m+d+3*newBit n t v)%6 = (phase n t+k+3*(v%2)+d)%6 := by
  unfold newBit phase
  omega

theorem tax_identity {n t v m k : Nat} (ready : Ready n t) (cross : Cross n t v m)
    (mk : m=n+k) :
    waitFor n t v m = tax ((phase n t+k+3*(v%2))%6) ∧
    phase (m+waitFor n t v m) (waitFor n t v m) =
      (phase n t+k+3*(v%2)+waitFor n t v m)%6 := by
  constructor
  · unfold waitFor
    rw [tax_delay (show newBit n t v < 2 from Nat.mod_lt _ (by omega))]
    exact congrArg tax (phase_step n t v m k 0 mk)
  · unfold phase
    rw [(next_ready ready cross).2]
    exact phase_step n t v m k _ mk

end Bell295
