import jumps.Map295

/-!
Simulation of the reader by the compressed integer cursor. The only
approximation theorem supplied by the caller is Comparison.
-/
namespace Check295
open Bell295 Bell295.Writer
set_option autoImplicit false

def cursor (n t e : Nat) : Cursor := ⟨Bell295.phase n t,phase n e,t⟩

theorem phase_add (n k e b : Nat) :
    phase (n+k) (e+b) = phase n e + (k:Int)*M - (b:Int)*P := by
  unfold phase
  rw [Int.ofNat_add,Int.ofNat_add,Int.add_mul,Int.add_mul]
  omega

theorem phase_bound {n k e b : Nat} (d : Nat)
    (h : phase n e + (k:Int)*M ≥ (b:Int)*P) :
    (d:Int)*M ≤ phase (n+k+d) (e+b) := by
  rw [Nat.add_assoc,phase_add,Int.ofNat_add,Int.add_mul]
  omega

theorem tick_eq {n t e v : Nat} {m : Mark}
    (ready : Ready n t) (par : v%2=m.odd)
    (cross : Cross n t v (n+cuts m.bits (phase n e))) :
    let k := cuts m.bits (phase n e)
    let d := waitFor n t v (n+k)
    tick m.bits m.odd (cursor n t e) = cursor (n+k+d) d (e+m.bits) := by
  intro k d
  have ⟨taxEq,rEq⟩ := tax_identity (k:=k) ready cross rfl
  change d = _ at taxEq
  change Bell295.phase (n+k+d) d = _ at rEq
  unfold tick cursor
  dsimp only
  rw [← par, ←taxEq, rEq]
  congr 1
  rw [Nat.add_assoc,phase_add]

private theorem lift_aux {ms : List Mark} {vs : List Nat} {e f margin : Nat}
    (cmp : Comparison) (mg : margin ≤ H) (matchers : Matches q margin e ms vs f)
    (n t : Nat) (ready : Ready n t) (lo : 48000 ≤ n)
    (bound : n+7*ms.length+100 ≤ H) (nonneg : (t:Int)*M ≤ phase n e)
    (passes : Pass (cursor n t e) ms) : ReadCert n t vs := by
  induction matchers generalizing n t with
  | nil => cases passes
  | @cons e f m v ms vs cover _ ih =>
    have short := ready.2.1
    rw [List.length_cons] at bound
    have classified (bits : 1 ≤ m.bits ∧ m.bits ≤ 3) :=
      cmp lo (by omega) short bits mg cover nonneg
    cases passes with
    | stop bits halt =>
      change hit m.bits t (phase n e) at halt
      have gate := (classified bits).2.2.2.1 halt
      exact .hit ⟨0,halt.2.1,by intro i hi; omega,gate⟩
    | read bits safe tail =>
      obtain ⟨⟨_,hi⟩,phaseLo,cross,_,ok⟩ := classified bits
      have ready' := (next_ready ready cross).1
      have short' := ready'.2.1
      rw [tick_eq ready cover.1 cross] at tail
      apply ReadCert.read (ok safe) cross
      exact ih _ _ ready' (by omega) (by omega) (phase_bound _ phaseLo) tail

theorem start_ready : Ready 48586 1 := by
  have h := width_parity 48586
  have h' := width_parity (48586-1)
  unfold Ready
  omega

theorem lift {ms : List Mark} {vs : List Nat} {e margin : Nat}
    (cmp : Comparison) (matchers : Matches q margin 0 ms vs e)
    (bound : 48586+7*ms.length+100 ≤ H) (mg : margin ≤ H)
    (passes : Pass start ms) : ReadCert 48586 1 vs :=
  lift_aux cmp mg matchers 48586 1 start_ready (by decide) bound (by decide +kernel) passes

#print axioms lift
end Check295
