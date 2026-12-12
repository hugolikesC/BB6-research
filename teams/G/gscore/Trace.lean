import reader.Read295

/-!
Endpoint version of the group reader lemmas in `reader.Ghost295`,
`reader.Pending295` and `reader.Cross295`. Their backward inductions are
specialized here to a fixed terminal queue. The final continuation keeps
the exact list of entries appended after the certified writer prefix.
-/
namespace Bell295.AtGate
set_option autoImplicit false
set_option maxHeartbeats 800000

inductive ToGate (z : Queue) : Queue → Prop
  | stop (g : Gate z) : ToGate z z
  | prev {s t : Queue} (h : GhostStep s t) (r : ToGate z t) : ToGate z s

variable {z : Queue}

-- A functional dispatch used only to prove uniqueness. Certain exceptional
-- values have no GhostStep derivation even if this function returns a value.
private def view (s : Queue) : Option Queue :=
  let v := s.Q.headD 0
  if fibB s.n+2 ≤ s.x then some ⟨s.n+1,s.Q,s.x-fibB s.n-1⟩
  else if s.x = fibB s.n+1 then some ⟨s.n,s.Q.tail,v+fibB s.n+3⟩
  else if 2 ≤ s.x then some ⟨s.n,s.Q,s.x+2⟩
  else if 2*fibB (s.n+2) ≤ v then none
  else some ⟨s.n,(v+1)::s.Q.tail,reset s.n v⟩

private theorem step_eq {s t : Queue} (h : GhostStep s t) :
    view s = some t := by
  cases h with
  | up n x Q hn hx => simp [view,hx]
  | take n v Q hn =>
    simp only [view]
    rw [if_neg (by omega), if_pos trivial]
    rfl
  | pair n x Q hn lo hi =>
    simp only [view]
    rw [if_neg (by omega), if_neg (by omega), if_pos lo]
  | test n v Q hn clear =>
    have u := B_lower n
    have p : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
    unfold Clear at clear
    have a : ¬ 2*fibB (n+2) ≤ v := by omega
    simp only [view,List.headD_cons,List.tail_cons]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg a]

private theorem gate_eq {s : Queue} (g : Gate s) : view s = none := by
  rcases s with ⟨n,L,x⟩
  rcases g with ⟨v,Q,e,hn,hv⟩
  simp only [Queue.mk.injEq] at e
  obtain ⟨_,rfl,rfl⟩ := e
  change 3 ≤ n at hn
  change 2*fibB (n+2) ≤ v at hv
  have u := B_lower n
  simp only [view,List.headD_cons]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hv]

theorem step_forward {s t : Queue} (h : GhostStep s t) (stop : ToGate z s) :
    ToGate z t := by
  cases stop with
  | stop g =>
    have eq := (gate_eq g).symm.trans (step_eq h)
    contradiction
  | prev k r =>
    rw [Option.some.inj ((step_eq h).symm.trans (step_eq k))]
    exact r

theorem write_forward {s t : Queue} {E : List Nat} (w : Writes s E t)
    (stop : ToGate z (extend s E)) : ToGate z t := by
  induction w with
  | done => simpa only [extend_nil] using stop
  | next h _ ih => exact ih (step_forward (h.project _) stop)


theorem ToGate.realize {s : Queue} (stop : ToGate z s) (R : List Nat) :
    ∃ E, Writes (extend s R) E (extend z (R ++ E)) ∧ Gate (extend z (R ++ E)) := by
  induction stop generalizing R with
  | stop g =>
    refine ⟨[],?_⟩
    rw [List.append_nil]
    exact ⟨.done _,g.extend_right R⟩
  | prev h _ ih =>
    obtain ⟨E,st⟩ := (h.extendBoth R).realize
    rw [extend_concat] at st
    obtain ⟨F,tail,gate⟩ := ih (R ++ E)
    refine ⟨E ++ F,?_⟩
    rw [← List.append_assoc]
    exact ⟨.next st tail,gate⟩

theorem transfer {s t : Queue} {E : List Nat} (w : Writes s E t)
    (stop : ToGate z (extend s E)) :
    ∃ F, Writes s (E ++ F) (extend z F) ∧ Gate (extend z F) := by
  obtain ⟨F,tail,gate⟩ := (write_forward w stop).realize []
  rw [extend_nil] at tail
  exact ⟨F,w.trans tail,gate⟩

/-- Evaluate a whole interval of pair rows. Endpoints include both equality
and the first value above equality. The same level can never overshoot by two. -/
theorem count_up {n x y : Nat} {Q : List Nat}
    (hn : 2 ≤ n) (lo : 2 ≤ x) (le : x ≤ y) (hi : y ≤ width n+1)
    (par : x%2 = y%2) (halt : ToGate z ⟨n,Q,y⟩) : ToGate z ⟨n,Q,x⟩ := by
  unfold width at hi
  suffices res : ∀ fuel, y ≤ x + fuel → ToGate z ⟨n,Q,x⟩ from res y (by omega)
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
    (halt : ToGate z ⟨n+1,Q,1⟩) : ToGate z ⟨n,Q,width n+1⟩ := by
  unfold width
  refine .prev (.up _ _ _ hn (by omega)) ?_
  rw [show fibB n + 1 + 1 - fibB n - 1 = 1 by omega]
  exact halt

theorem test_last {n v : Nat} {Q : List Nat} (hn : 3 ≤ n)
    (even : width n % 2 = 0) (clear : Clear n v)
    (halt : ToGate z ⟨n,(v+1)::Q,width n⟩) : ToGate z ⟨n,v::Q,1⟩ := by
  have ⟨a,b,c⟩ := reset_bounds n v hn
  exact .prev (.test _ _ _ hn clear) (count_up (by omega) a b (by omega)
    (c.trans even.symm) halt)

theorem test_first {n v : Nat} {Q : List Nat} (hn : 3 ≤ n)
    (odd : width n % 2 = 1) (clear : Clear n v)
    (halt : ToGate z ⟨n+1,(v+1)::Q,1⟩) : ToGate z ⟨n,v::Q,1⟩ := by
  have ⟨a,b,c⟩ := reset_bounds n v hn
  exact .prev (.test _ _ _ hn clear)
    (count_up (by omega) a (by omega) (by omega) (by omega) (go_over (by omega) halt))

theorem pending_clear {n t v : Nat} {Q : List Nat} (ready : Ready n t)
    (ok : AllClear n t v) (halt : ToGate z ⟨n,(v+t)::Q,width n⟩) :
    ToGate z (pending n t (v::Q)) := by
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

/-- Backwards induction across the forced upper branches. The identity
for x holds at the entrance to each level. -/
theorem climb {Q : List Nat} {m target : Nat}
    (lower : height (m-1) ≤ target) (upper : target < height m)
    (finish : ∀ x, 2 ≤ x → x ≤ width m+1 →
      x + height (m-1) = target+2 → ToGate z ⟨m,Q,x⟩)
    (fuel j x : Nat) (hj : 2 ≤ j) (jm : j ≤ m) (f : m ≤ j+fuel)
    (lo : 2 ≤ x) (eq : x + height (j-1) = target + 2) :
    ToGate z ⟨j,Q,x⟩ := by
  induction fuel generalizing j x with
  | zero =>
    obtain rfl : j=m := by omega
    have hh := height_prev (show 1 ≤ j by omega)
    exact finish x lo (by omega) eq
  | succ fuel ih =>
    by_cases e : j=m
    · subst j
      have hh := height_prev (show 1 ≤ m by omega)
      exact finish x lo (by omega) eq
    · have hh := height_prev (show 1 ≤ j by omega)
      have le := height_monotone (show j ≤ m-1 by omega)
      unfold width at hh
      have step : fibB j + 3 ≤ x := by omega
      refine .prev (.up _ _ _ (by omega) (by omega)) ?_
      apply ih
      · omega
      · omega
      · omega
      · omega
      · rw [Nat.add_sub_cancel]
        omega

theorem cross_finish {m x target : Nat} {Q : List Nat}
    (hm : 2 ≤ m) (lo : 2 ≤ x) (hi : x ≤ width m+1)
    (eq : x + height (m-1) = target+2)
    (halt : ToGate z (pending (m+delay m (target%2)) (delay m (target%2)) Q)) :
    ToGate z ⟨m,Q,x⟩ := by
  have hh := height_prev (show 1 ≤ m by omega)
  by_cases e : delay m (target%2) = 0
  · have par := delay_zero_iff.mp e
    rw [e, Nat.add_zero] at halt
    change ToGate z ⟨m,Q,width m⟩ at halt
    exact count_up hm lo (by omega) (by omega) (by omega) halt
  · have par := mt delay_zero_iff.mpr e
    rw [pending, if_neg e, Nat.add_sub_cancel] at halt
    exact count_up hm lo hi (by omega) (by omega) (go_over (by omega) halt)

/-- At equality, consume v+t. In all cases the first up row is mandatory. -/
theorem take_to_cross {n t v m : Nat} {Q : List Nat}
    (ready : Ready n t) (cross : Cross n t v m)
    (halt : ToGate z (pending (m+waitFor n t v m) (waitFor n t v m) Q)) :
    ToGate z ⟨n,(v+t)::Q,width n⟩ := by
  have hn := ready.1
  have ⟨gt,le,lt⟩ := cross
  unfold waitFor at halt
  rw [newBit_eq ready] at halt
  refine .prev (.take n (v+t) Q (by omega)) (.prev (.up _ _ _ (by omega) (by omega)) ?_)
  apply climb le lt (fun _ lo hi eq => cross_finish (by omega) lo hi eq halt) m
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.add_sub_cancel]
    omega


/-- Each entry in `L` is cleared and taken. No test on the new head has
been executed yet. The remaining delay belongs to that new head. -/
inductive Reads : Nat → Nat → List Nat → Nat → Nat → Prop
  | nil (n t : Nat) : Reads n t [] n t
  | read {n t v m a b : Nat} {L : List Nat}
      (ok : AllClear n t v) (cross : Cross n t v m)
      (tail : Reads (m+waitFor n t v m) (waitFor n t v m) L a b) :
      Reads n t (v::L) a b

theorem Reads.append {n t a b c d : Nat} {L R : List Nat}
    (left : Reads n t L a b) (right : Reads a b R c d) :
    Reads n t (L ++ R) c d := by
  induction left with
  | nil => exact right
  | read ok cross _ ih => exact .read ok cross (ih right)

theorem Reads.sound {n t a b : Nat} {L R : List Nat} (trace : Reads n t L a b)
    (ready : Ready n t) (halt : ToGate z (pending a b R)) :
    ToGate z (pending n t (L ++ R)) := by
  induction trace with
  | nil => exact halt
  | read ok cross _ ih =>
    exact pending_clear ready ok (take_to_cross ready cross (ih (next_ready ready cross).1 halt))

/-- The output at delay one is still the original, unincremented value. -/
theorem reach {n v : Nat} {L R E : List Nat} {s : Queue}
    (writer : Writes seed E s) (history : seed.Q ++ E = L ++ (v::R))
    (reads : Reads 2 0 L n 1) (hn : 3 ≤ n) (big : 2*fibB (n+2) ≤ v) :
    ∃ F, Writes s F ⟨n,v::(R ++ F),1⟩ ∧ Gate ⟨n,v::(R ++ F),1⟩ := by
  let goal : Queue := ⟨n,v::R,1⟩
  have terminal : ToGate goal (pending n 1 (v::R)) := by
    rw [pending,if_neg (by decide : ¬1=0),show n-1+1=n by omega]
    exact .stop ⟨v,R,rfl,hn,big⟩
  have from_seed : ToGate goal (extend seed E) := by
    change ToGate goal ⟨1,seed.Q ++ E,4⟩
    rw [history]
    refine .prev (.up 1 4 _ (by decide) (by decide))
      (.prev (.pair 2 2 _ (by decide) (by decide) (by decide)) ?_)
    exact reads.sound (by unfold Ready; omega) terminal
  obtain ⟨F,tail,gate⟩ := (write_forward writer from_seed).realize []
  rw [extend_nil] at tail
  exact ⟨F,tail,gate⟩

#print axioms reach
end Bell295.AtGate
