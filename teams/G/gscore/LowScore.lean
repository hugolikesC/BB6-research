import gscore.Cutoff
import gscore.LowCheck

/-!
Reduce the actual gate score to a congruence using the previous level.
Only the register labels, two Fibonacci residues, and 49 times the
original total of the consumed entries survive.
-/
namespace Check295.Exact
open Bell295 Bell295.ExactSum
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192

private theorem fib_rel (n : Nat) : fib (n+4) = 2*fib (n+2) + fib (n+1) := by
  have a : fib (n+4) = fib (n+3) + fib (n+2) := rfl
  have b : fib (n+3) = fib (n+2) + fib (n+1) := rfl
  omega

private theorem score_rel {s : Queue} {L A : Nat}
    (gate : Gate s) (last : residueAt s 1024)
    (len : s.Q.length + 4 + A + 2*L = fib (s.n+4)) :
    EqM baseMod (49*queueScore s + (49*A+98*L+336*fib (s.n+2)+322*fib (s.n+1)))
      (2293+49*(s.n+s.n%2)) := by
  have balance := gate.score_balance
  rw [tailOnes_eq] at balance
  obtain ⟨v,Q,_,hn,_⟩ := gate
  obtain ⟨z,e⟩ := last
  change 49*s.Q.sum + 21*fibB (s.n-1) + 14*fibB (s.n-2) = 9+baseMod*z at e
  have b₀ := B_fib (s.n-2)
  have b₁ := B_fib (s.n-1)
  have b₂ := B_fib s.n
  have b₃ : fibB (s.n+1) + 2 = fib (s.n+4) := B_fib (s.n+1)
  rw [show s.n-2+3=s.n+1 by omega] at b₀
  rw [show s.n-1+3=s.n+2 by omega] at b₁
  have eq : fib (s.n+3) = fib (s.n+2) + fib (s.n+1) := rfl
  have f := fib_rel s.n
  have form : 49*queueScore s + (49*A+98*L+336*fib (s.n+2)+322*fib (s.n+1)) =
      2293+49*(s.n+s.n%2) + baseMod*(16*z) := by
    rw [Nat.mul_left_comm baseMod 16]
    omega
  rw [form]
  have zero : EqM baseMod (baseMod*(16*z)) 0 := by
    unfold EqM
    rw [Nat.mod_eq_zero_of_dvd (show baseMod ∣ baseMod*(16*z) from ⟨_,rfl⟩),Nat.zero_mod]
  exact (EqM.self _ _).add zero

private theorem power_rel {s : Queue} {L A e : Nat}
    (eq : 2*e + (s.n-1) + 4*L + 3*(8+A) = 3*fib (s.n+4)) :
    EqM baseMod (49*(2*e)+(49*(s.n-1)+196*L+3*(392+49*A)))
      (147*(2*fib (s.n+2)+fib (s.n+1))) := by
  rw [fib_rel] at eq
  have h : 49*(2*e)+(49*(s.n-1)+196*L+3*(392+49*A)) =
      147*(2*fib (s.n+2)+fib (s.n+1)) := by omega
  rw [h]
  exact EqM.self _ _

private theorem transport_mass {x u a : Nat}
    (h : EqM (2^3072) x (49*u)) (checked : x = massLow) (orig : a = u) :
    EqM baseMod massLow (49*a) := by
  subst x u
  exact h

private theorem checked_terms {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    EqM baseMod massLow (49*past.sum) ∧
    EqM baseMod fibLow1 (fib (hitLevel+1)) ∧ EqM baseMod fibLow2 (fib (hitLevel+2)) := by
  have f := fibPair_ok baseMod 840 (hitLevel+1) (by decide +kernel)
  rw [fib_checked] at f
  exact ⟨transport_mass (x:=totalModFor 3072 code) (u:=totalFor code)
    (totalMod_ok 3072) mass_checked w.total,f⟩

private theorem cancel49 {x y : Nat} (h : EqM baseMod (49*x) (49*y)) :
    EqM baseMod x y := by
  have a := (EqM.self baseMod inv49).mul h
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at a
  have l := inverse.mul (EqM.self _ x)
  have r := inverse.mul (EqM.self _ y)
  rw [Nat.one_mul] at l r
  exact l.symm.trans (a.trans r)

theorem Witness.score_low {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    queueScore s % 2^3072 = scoreLow := by
  obtain ⟨e,tr⟩ := w.written.weighted
  obtain ⟨f,_,len⟩ := tr.terminal w.gate w.history
  have eq := score_rel (L:=past.length) (A:=past.sum) w.gate w.residue (by omega)
  rw [w.level,w.length] at eq
  obtain ⟨a,b,c⟩ := checked_terms w
  have residue := ((a.add (EqM.self _ (98*(hitIndex+4)))).add ((EqM.self _ 336).mul c)).add
    ((EqM.self _ 322).mul b)
  have goal := ((EqM.self _ (49*queueScore s)).add residue).trans (eq.trans score_check.symm)
  have reduced := cancel49 (goal.cancel (by decide +kernel))
  unfold EqM at reduced
  rw [Nat.mod_eq_of_lt low_bounds.1] at reduced
  exact reduced

theorem Witness.power_low {s : Queue} {E past vs : List Nat} {e : Nat}
    (w : Witness s E past vs) (tr : Weighted seed E s e) :
    e % 2^3071 = powerLow := by
  have eq := power_rel (s:=s) (tr.terminal w.gate w.history).2.1
  rw [w.level,w.length] at eq
  obtain ⟨a,b,c⟩ := checked_terms w
  have residue := (EqM.self baseMod (49*(hitLevel-1)+196*(hitIndex+4))).add
    ((EqM.self _ 3).mul ((EqM.self _ 392).add a))
  have val := (EqM.self _ 147).mul (((EqM.self _ 2).mul c).add b)
  have goal := ((EqM.self _ (49*(2*e))).add residue).trans
    (eq.trans (val.symm.trans power_check.symm))
  have reduced := cancel49 (goal.cancel (by decide +kernel))
  change (2*e)%(2*2^3071) = (2*powerLow)%(2*2^3071) at reduced
  rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_eq_of_lt low_bounds.2] at reduced
  omega

#print axioms Witness.score_low
#print axioms Witness.power_low
end Check295.Exact
