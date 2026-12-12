import Raw
import Quadrant

/- Check exactly what bounded-gap sampling means, including sentinels.
   A nonhalting run has a represented safe point at arithmetic index n or
   n+1 for every n. The absolute machine time is at least n/2.
   This does not imply a uniform upper bound on raw elapsed time. -/
namespace RawReview
open Ternary

theorem good {x y : Nat} (h : ¬Hit (x,y)) : Safe x y ∧ 2 ≤ y := by
  have g : ¬ (x = 0 ∨ y ≤ 1) := by
    intro f
    exact h ⟨1,by rw [arRun,arStep,if_pos f,arRun]⟩
  have ha : 1 ≤ x := by omega
  have hb : 2 ≤ y := by omega
  exact ⟨⟨ha,by omega,fun d => h ((hit_iff_diagonal x y ha hb).mpr d)⟩, hb⟩

theorem sample {X : Type} {M : Machine} {cfg : X → Cfg} {xy : X → Pair}
    (live : ∀ x, cfg x ≠ .halt) (advance : ∀ x, Advance M cfg xy x)
    (x : X) (hn : ¬Halts M (cfg x)) (n : Nat) :
    ∃ y t k, R M (cfg x) t (cfg y) ∧ arRun k (some (xy x)) = some (xy y) ∧
      n ≤ k ∧ k ≤ n+1 ∧ k ≤ 2*t ∧ Safe (xy y).1 (xy y).2 ∧ 2 ≤ (xy y).2 := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases n with
    | zero =>
      have h : ¬Hit (xy x) := fun a => hn ((equiv _ _ _ live advance x).mpr a)
      have s := good (x := (xy x).1) (y := (xy x).2) h
      exact ⟨x,0,0,rfl,rfl,by omega,by omega,by omega,s⟩
    | succ n =>
      rcases advance x with stop | ⟨z,i,j,hi,hj,j2,r,a⟩
      · exact False.elim (hn stop.1)
      have nz : ¬Halts M (cfg z) := fun h => hn (r.halts.mpr h)
      by_cases done : n+1 ≤ j
      · have h : ¬Hit (xy z) := fun w => nz ((equiv _ _ _ live advance z).mpr w)
        have s := good (x := (xy z).1) (y := (xy z).2) h
        exact ⟨z,i,j,r,a,done,by omega,by omega,s⟩
      · obtain ⟨y,t,k,r',a',lo,up,b,s⟩ := ih (n+1-j) (by omega) z nz
        exact ⟨y,i+t,j+k,r.trans r',by rw [ar_add,a,a'],by omega,by omega,by omega,s⟩

set_option maxRecDepth 4000 in
theorem sampled446 (h : ¬halted code446) (n : Nat) :
    ∃ y t k, encodeT (RawReview.run code446 (127+t) blank) = Line446.cfg y ∧
      arRun k (some (1,9)) = some (Line446.xy y) ∧ n ≤ k ∧ k ≤ n+1 ∧ k ≤ 2*t ∧
      Safe (Line446.xy y).1 (Line446.xy y).2 ∧ 2 ≤ (Line446.xy y).2 := by
  have e : R m446 Ternary.blank 127 (Line446.cfg (false,4,1)) := entry446
  have nh := mt ((haltT _ _ step446).trans e.halts).mpr h
  obtain ⟨y,t,k,r,a,s⟩ := sample (fun x h => by contradiction) Line446.advance _ nh n
  exact ⟨y,t,k,by rw [runT _ _ step446, blankT]; exact e.trans r, a,s⟩

theorem sampled468 (h : ¬halted code468) (n : Nat) :
    ∃ y t k, encodeT (RawReview.run code468 (76+t) blank) = Line468.cfg y ∧
      arRun k (some (4,2)) = some (Line468.xy y) ∧ n ≤ k ∧ k ≤ n+1 ∧ k ≤ 2*t ∧
      Safe (Line468.xy y).1 (Line468.xy y).2 ∧ 2 ≤ (Line468.xy y).2 := by
  have e : R m468 Ternary.blank 76 (Line468.cfg (false,2,0)) := entry468
  have nh := mt ((haltT _ _ step468).trans e.halts).mpr h
  obtain ⟨y,t,k,r,a,s⟩ := sample (fun x h => by contradiction) Line468.advance _ nh n
  exact ⟨y,t,k,by rw [runT _ _ step468, blankT]; exact e.trans r, a,s⟩

-- Equality with the absorbing halt at t+1 gives only an upper bound on its own.
def ExactStop (M : Machine) (c : Cfg) (n : Nat) :=
  Ternary.run M n c = .halt ∧ ∀ i, i < n → Ternary.run M i c ≠ .halt

theorem atLast {M : Machine} {s : Cfg} {n : Nat}
    (stop : R M s (n+1) .halt) (pred : Ternary.run M n s ≠ .halt) :
    ExactStop M s (n+1) := by
  refine ⟨stop,?_⟩
  intro i lt h
  have bad := (live_ne pred M rfl h).1
  omega

theorem stop446 (p : Bool) (a : Nat) :
    ExactStop m446 (Line446.cfg (p,a,0)) 7 := by
  apply atLast
  · cases p
    · exact even00 a
    · exact odd00 a
  · cases p <;> intro h <;> exact Cfg.noConfusion h

theorem stop468 (f : Nat) : ExactStop m468 (Line468.family 0 1 f) 6 := by
  unfold Line468.family
  rw [show ones (2*0) nilT = nilT by rfl, pad0]
  apply atLast (stopOne f)
  intro h
  exact Cfg.noConfusion h

#print axioms stop446
#print axioms stop468
#print axioms sampled446
#print axioms sampled468
end RawReview
