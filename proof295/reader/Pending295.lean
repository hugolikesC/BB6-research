import reader.Ghost295

/-!
The tests attached to an entry are conditional on earlier tests passing.
No information about the untouched suffix is used in these proofs.
-/
namespace Bell295
set_option autoImplicit false

def pending (n t : Nat) (Q : List Nat) : Queue :=
  if t=0 then ⟨n,Q,width n⟩ else ⟨n-t+1,Q,1⟩

def AllClear (n t v : Nat) := ∀ j, j<t → Clear (n-t+1+j) (v+j)
def Hits (n t v : Nat) :=
  ∃ j, j<t ∧ (∀ i, i<j → Clear (n-t+1+i) (v+i)) ∧ 2*fibB (n-t+1+j+2) ≤ v+j

/-- Evaluate a whole interval of pair rows. Endpoints include both equality
and the first value above equality. The same level can never overshoot by two. -/
theorem count_up {n x y : Nat} {Q : List Nat}
    (hn : 2 ≤ n) (lo : 2 ≤ x) (le : x ≤ y) (hi : y ≤ width n+1)
    (par : x%2 = y%2) (halt : GhostHalt ⟨n,Q,y⟩) : GhostHalt ⟨n,Q,x⟩ := by
  unfold width at hi
  suffices res : ∀ fuel, y ≤ x + fuel → GhostHalt ⟨n,Q,x⟩ from res y (by omega)
  intro fuel hf
  induction fuel generalizing x with
  | zero =>
    have e : x = y := by omega
    rw [e]
    exact halt
  | succ fuel ih =>
    by_cases e : x = y
    · rw [e]; exact halt
    · refine .prev (.pair n x Q hn lo (by omega)) ?_
      apply ih <;> omega

theorem go_over {n : Nat} {Q : List Nat} (hn : 1 ≤ n)
    (halt : GhostHalt ⟨n+1,Q,1⟩) : GhostHalt ⟨n,Q,width n+1⟩ := by
  unfold width
  refine .prev (.up _ _ _ hn (by omega)) ?_
  rw [show fibB n + 1 + 1 - fibB n - 1 = 1 by omega]
  exact halt

theorem reset_bounds (n v : Nat) (hn : 3 ≤ n) :
    2 ≤ reset n v ∧ reset n v ≤ width n ∧ reset n v % 2 = 0 := by
  have h := B_lower n
  unfold reset width
  split <;> omega

theorem test_last {n v : Nat} {Q : List Nat} (hn : 3 ≤ n)
    (even : width n % 2 = 0) (clear : Clear n v)
    (halt : GhostHalt ⟨n,(v+1)::Q,width n⟩) : GhostHalt ⟨n,v::Q,1⟩ := by
  have ⟨a,b,c⟩ := reset_bounds n v hn
  exact .prev (.test _ _ _ hn clear) (count_up (by omega) a b (by omega)
    (c.trans even.symm) halt)

theorem test_first {n v : Nat} {Q : List Nat} (hn : 3 ≤ n)
    (odd : width n % 2 = 1) (clear : Clear n v)
    (halt : GhostHalt ⟨n+1,(v+1)::Q,1⟩) : GhostHalt ⟨n,v::Q,1⟩ := by
  have ⟨a,b,c⟩ := reset_bounds n v hn
  exact .prev (.test _ _ _ hn clear)
    (count_up (by omega) a (by omega) (by omega) (by omega) (go_over (by omega) halt))

theorem pending_clear {n t v : Nat} {Q : List Nat} (ready : Ready n t)
    (ok : AllClear n t v) (halt : GhostHalt ⟨n,(v+t)::Q,width n⟩) :
    GhostHalt (pending n t (v::Q)) := by
  obtain ⟨hn,ht,even,odd⟩ := ready
  have cases : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact halt
  · have h := ok 0 (by omega)
    have e : n-1+1 = n := by omega
    simp only [pending, if_neg (by decide : ¬ 1=0), e, Nat.add_zero] at h ⊢
    exact test_last (by omega) (even (by omega)) h halt
  · have h := ok 0 (by omega)
    have h' := ok 1 (by omega)
    have e : n-2+1 = n-1 := by omega
    have e' : n-1+1 = n := by omega
    simp only [pending, if_neg (by decide : ¬ 2=0), e, e', Nat.add_zero] at h h' ⊢
    apply test_first (by omega) (odd rfl) h
    rw [e']
    exact test_last (by omega) (even (by omega)) h' halt

theorem pending_hit {n t v : Nat} {Q : List Nat} (ready : Ready n t) (hit : Hits n t v) :
    GhostHalt (pending n t (v::Q)) := by
  obtain ⟨hn,ht,_,odd⟩ := ready
  obtain ⟨j,lt,ok,stop⟩ := hit
  rw [pending, if_neg (by omega)]
  have cases : j=0 ∨ (j=1 ∧ t=2) := by omega
  rcases cases with rfl|⟨rfl,rfl⟩
  · exact .stop ⟨v,Q,rfl,show 3 ≤ n-t+1 by omega,stop⟩
  · have h := ok 0 (by omega)
    have e : n-2+1 = n-1 := by omega
    rw [e] at h stop ⊢
    apply test_first (by omega) (odd rfl) h
    exact .stop ⟨v+1,Q,rfl,show 3 ≤ n-1+1 by omega,stop⟩

end Bell295
