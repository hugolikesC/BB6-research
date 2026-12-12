import Witness
import HydraOrbit
import Transfer

/- Connect two separate proof chains by uniqueness, without evaluating a
   power tower or importing a rule from one into the other. -/
namespace Audit
set_option autoImplicit false
set_option maxRecDepth 4096

theorem first_unique {m : Table} {s t : Nat} (a : First m s) (b : First m t) : s = t := by
  have h : ¬ s < t := fun e => b.2 _ e a.1
  have k : ¬ t < s := fun e => a.2 _ e b.1
  omega

theorem identical {m : Table} {s t u v : Nat} {c d : View}
    (a : First m s) (b : First m t) (sc : Score (run m s blank) u) (tc : Score (run m t blank) v)
    (h : view (run m s blank) = c) (k : view (run m t blank) = d) :
    s = t ∧ u = v ∧ c = d := by
  have z := first_unique a b
  subst t
  exact ⟨rfl,unique_score sc tc,h.symm.trans k⟩

open scoped Window Champion in
theorem agreement :
    Tally = runtime6 ∧ Total = ones6 ∧ Window.decode (third).endF = cv Champion.finalTape :=
  identical Window.exact.1 champion_raw.1 Window.exact.2.1 champion_raw.2.1
    Window.exact.2.2.2 champion_raw.2.2

theorem equal_x (n : Nat) : H.x n = Antihydra.x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [H.x,Antihydra.x,Antihydra.H,ih]; omega

theorem equal_credit (n : Nat) : H.balance n = Antihydra.credit n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [H.next, Antihydra.credit, ih, equal_x]

theorem equal_cost (x a : Nat) (h : x ≥ 6) : H.cost x a = Antihydra.cost x a := by
  let k := x/2-3
  have p : x = 2*k+6 ∨ x = 2*k+7 := by unfold k; omega
  have h0 : (x-6)/2=k := by unfold k; omega
  unfold Antihydra.cost
  rw [h0]
  rcases p with p|p
  · rw [p, (H.costs _ _).1, if_pos (by omega)]
  · rw [p, if_neg (by omega)]
    cases a with
    | zero => exact (H.costs k 0).2.2
    | succ a => exact (H.costs k a).2.1

theorem equal_clock (n : Nat) : H.time n = Antihydra.clock n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := H.lower n
    rw [H.time,Antihydra.clock,ih,equal_cost _ _ (by omega),equal_x,equal_credit]

theorem from_blank {m : Table} {t : Nat} {h : Int} {v : View}
    (a : Walk m (view blank) t h v) :
    let s := run m t blank
    s.q = v.q ∧ s.p = h ∧ view s = v := by
  obtain ⟨e,k⟩ := a.apply (s := blank) rfl
  exact ⟨congrArg View.q e,k.trans (Int.zero_add _),e⟩

theorem startup_coordinates (w : Bool) (d : Move) :
    let s := run (hydra w d) 11 blank
    let f := run (hydra w d) 12 blank
    s.q = Q.E ∧ s.p = 1 ∧ view s = H.gate 0 4 ∧
    f.q = Q.F ∧ f.p = 0 ∧ view f = right Q.F (ones 3 nil) (ones 2 nil) := by
  have e := from_blank (H.startup w d)
  have b : H.wall 0 = nil := push_zero
  have u : Walk (hydra w d) (H.gate 0 4) 1 (-1) (right Q.F (ones 3 nil) (ones 2 nil)) := by
    unfold H.gate
    rw [b]
    rfl
  have g := from_blank ((H.startup w d).join u)
  exact ⟨e.1,e.2.1,e.2.2,g⟩

#print axioms agreement
#print axioms equal_credit
#print axioms equal_clock
#print axioms startup_coordinates
end Audit
