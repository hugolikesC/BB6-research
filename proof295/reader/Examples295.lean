import reader.Tax295

/-!
Regression tests. These short lists are independent reader examples.
They make no claim about being emissions of the actual machine.
-/
namespace Bell295
set_option autoImplicit false

-- H₂ + 7 = H₃. Equality is assigned to the *next* crossing.
example : Cross 2 0 7 4 := by unfold Cross; decide
example : ¬ Cross 2 0 7 3 := by unfold Cross; decide
example : waitFor 2 0 7 4 = 0 := by decide

-- One pending test at level 4. The lower end of the gate strip is inclusive.
example (R : List Nat) : ReadCert 2 0 ([2,64] ++ R) := by
  refine .read (m:=3) (by intro j hj; omega) (by unfold Cross; decide) ?_
  change ReadCert 4 1 (64::R)
  exact .hit ⟨0,by decide,by intro i hi; omega,by decide⟩

-- Two pending tests at levels 6 and 7. A gate at 6 ends the computation.
example (R : List Nat) : ReadCert 2 0 ([20,174] ++ R) := by
  refine .read (m:=5) (by intro j hj; omega) (by unfold Cross; decide) ?_
  change ReadCert 7 2 (174::R)
  exact .hit ⟨0,by decide,by intro i hi; omega,by decide⟩

-- Safe first-level examples from all three strips.
example : AllClear 7 2 3 := by
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl|rfl <;> unfold Clear <;> decide
example : AllClear 7 2 40 := by
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl|rfl <;> unfold Clear <;> decide
example : AllClear 7 2 90 := by
  intro j hj
  have : j=0 ∨ j=1 := by omega
  rcases this with rfl|rfl <;> unfold Clear <;> decide
example : reset 6 90 = 4 ∧ reset 7 91 = 2 := by decide

-- The unused exceptional strips remain undecided.
example : ¬ Clear 4 11 ∧ ¬ Clear 4 12 ∧ ¬ Clear 4 31 ∧ ¬ Clear 4 32 ∧ ¬ Clear 4 63 := by
  unfold Clear; decide

#print axioms reader_to_gate
#print axioms tax_identity
end Bell295
