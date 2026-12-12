import gscore.Tail

/-!
Recover the actual suffix of consecutive ordinary pairs before the final
upper. Cutting a path at any earlier queue shortens both its emission list
and the suffix excluded from the bound on old entries. The upper register
bound in Stable then rules out an intervening upper by reverse induction.
-/
namespace Bell295.ExactSum
open Writer
set_option autoImplicit false
set_option maxHeartbeats 1800000

inductive PairRun (r : Nat) : Nat → Queue → Queue → Prop
  | done (Q : List Nat) (x : Nat) : PairRun r 0 ⟨r,Q,x⟩ ⟨r,Q,x⟩
  | snoc {k : Nat} {s : Queue} {Q : List Nat} {x : Nat}
      (before : PairRun r k s ⟨r,Q,x⟩) (hn : 2 ≤ r) (lo : 2 ≤ x) (hi : x ≤ fibB r) :
      PairRun r (k+1) s ⟨r,Q++PairWord r x Q,x+2⟩

private theorem split_write {s t : Queue} {E : List Nat} (path : Writes s E t) :
    (s = t ∧ E = []) ∨ ∃ u F G, E = F ++ G ∧ Writes s F u ∧ Step u G t := by
  induction path with
  | done => exact .inl ⟨rfl,rfl⟩
  | @next s u t a b h _ ih =>
    rcases ih with ⟨rfl,rfl⟩|⟨v,l,r,rfl,w,step⟩
    · exact .inr ⟨s,[],a,by simp,.done _,h⟩
    · exact .inr ⟨v,a++l,r,by simp,.next h w,step⟩

private theorem earlier_cut {k p l : Nat} {X Y : List Nat}
    (h : Earlier k p (X ++ Y)) (lim : k ≤ l + Y.length) : Earlier l p X := by
  induction X with
  | nil => trivial
  | cons x X ih =>
    rw [List.cons_append,Earlier,List.length_append] at h
    exact ⟨fun _ => h.1 (by omega),ih h.2⟩

private theorem earlier_step {s t : Queue} {F G : List Nat} {p : Nat}
    (h : Earlier t.Q.length p (seed.Q ++ (F ++ G))) (step : Step s G t) :
    Earlier s.Q.length p (seed.Q ++ F) := by
  rw [←List.append_assoc] at h
  apply earlier_cut h
  cases step <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

private theorem stable_seed (P : Nat) : Stable seed P := by
  constructor
  · simp [seed,credit,fibB]
    omega
  · intro _ h
    contradiction
  · intro h
    contradiction

private theorem pull_pairs {s : Queue} {E : List Nat} {P k : Nat}
    (path : Writes seed E s)
    (prior : Earlier s.Q.length (P+credit seed) (seed.Q ++ E))
    (small : s.x ≤ fibB s.n + 2) (big : P+credit s+4+2*k ≤ s.x) :
    ∃ u F, Writes seed F u ∧ PairRun s.n k u s := by
  induction k generalizing s E with
  | zero =>
    cases s
    exact ⟨_,_,path,.done _ _⟩
  | succ k ih =>
    rcases split_write path with ⟨rfl,_⟩|⟨v,F,G,rfl,before,step⟩
    · simp only [seed,credit] at big
      omega
    have old := earlier_step prior step
    have upper := (stable_of_writes before (stable_seed P) old).upper
    cases step with
    | pair n x Q hn lo hi =>
      obtain ⟨u,l,w,h⟩ := ih before old (by change x ≤ fibB n + 2; omega) (by simp only [credit] at big ⊢; omega)
      exact ⟨u,l,w,.snoc h hn lo hi⟩
    | up n x Q hn hx =>
      simp only [credit] at upper big
      omega
    | take n v Q hn =>
      simp only at small
      omega
    | small | mid | large =>
      simp only [credit] at big
      omega

theorem long_tail {s : Queue} {E past : List Nat} {P k : Nat}
    (path : Writes seed E s) (gate : Gate s)
    (hist : seed.Q ++ E = past ++ s.Q)
    (bound : ∀ v ∈ past, v ≤ P)
    (gap : P+s.n+4+2*k ≤ fibB (s.n-1)+2) :
    ∃ (r : Nat) (Q : List Nat) (u : Queue) (F : List Nat),
      2 ≤ r ∧ Writes seed F u ∧ PairRun r k u ⟨r,Q,fibB r+2⟩ ∧
      s = ⟨r+1,Q++[upV Q (fibB r+2)],1⟩ := by
  have prior : Earlier s.Q.length (P+credit seed) (seed.Q ++ E) := by
    rw [hist]
    exact earlier_mono (earlier_history _ bound) (Nat.le_add_right _ _)
  obtain ⟨_,_,eq,level,_⟩ := gate
  have one : s.x = 1 := congrArg Queue.x eq
  rcases split_write path with ⟨rfl,_⟩|⟨v,F,G,rfl,before,step⟩
  · contradiction
  have old := earlier_step prior step
  cases step with
  | up r x Q hn hx =>
    change x - fibB r - 1 = 1 at one
    have exact_x : x = fibB r + 2 := by omega
    subst x
    change 3 ≤ r + 1 at level
    simp only [Nat.add_sub_cancel] at gap
    obtain ⟨u,l,w,h⟩ := pull_pairs (k:=k) before old (Nat.le_refl _) (by
      simp only [credit]
      omega)
    refine ⟨r,Q,u,l,by omega,w,h,?_⟩
    rw [one]
  | take | pair | small | mid | large =>
    simp only at one
    omega

#print axioms long_tail
end Bell295.ExactSum

