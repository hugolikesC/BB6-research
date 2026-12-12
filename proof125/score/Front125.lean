import score.Prefix295
import score.Magnitude295

/-!
An upper bound on the first unread entry with no need to replay the
last batch. It applies whenever the initial queue has already been read.
The emitted entry may lie anywhere within its producer row.
-/
namespace Bell295
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem row_or_later {a b pre tail : List Nat} {v : Nat}
    (eq : a ++ b = pre ++ (v::tail)) :
    v ≤ a.sum ∨ ∃ x, pre = a ++ x ∧ b = x ++ (v::tail) := by
  induction a generalizing pre with
  | nil => exact .inr ⟨pre,rfl,eq⟩
  | cons u a ih =>
    cases pre with
    | nil =>
      have h : u = v := (List.cons.inj eq).1
      exact .inl (by rw [List.sum_cons,h]; omega)
    | cons z xs =>
      obtain ⟨he,ht⟩ := List.cons.inj eq
      rcases ih ht with h|⟨x,h,g⟩
      · exact .inl (by rw [List.sum_cons]; omega)
      · exact .inr ⟨x,by rw [h,← he,List.cons_append],g⟩

/-- A single issued value is charged to the potential immediately before
its row. The factor of 64 covers the largest possible six-bit row. -/
theorem Writes.issued_bound {s t : Queue} {E pre tail : List Nat} {v : Nat}
    (w : Writes s E t) (eq : E = pre ++ (v::tail)) :
    v ≤ 64*(potential s + pre.sum + 2*pre.length + 4*register t) := by
  induction w generalizing pre with
  | done =>
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    omega
  | @next s u t a b step rest ih =>
    rcases row_or_later eq with here|⟨x,h,g⟩
    · obtain ⟨_,trace⟩ := rest.weighted
      have price := step.envelope.2.1 (register t) trace.envelope.1
      have fee : (2:Nat)^rowBits a ≤ 64 := by cases step <;> simp only [rowBits] <;> decide
      have upper := Nat.mul_le_mul_left (s.Q.sum+4*register t) fee
      have sum := step.emission_bound.2
      unfold potential
      omega
    · have late := ih g
      have cost := step.ledger.1
      rw [h,List.length_append,raw_sum_append]
      omega

/-- The gate entry is bounded by the terminal Fibonacci value times
an absolute constant, independently of the size of the final tape. -/
theorem Writes.front_bound {origin s : Queue} {E pre : List Nat}
    (w : Writes origin E s) (g : Gate s)
    (hist : origin.Q ++ E = (origin.Q ++ pre) ++ s.Q) :
    s.Q.headD 0 ≤ 320*fib (s.n+4) := by
  obtain ⟨_,tr⟩ := w.weighted
  have formula := (tr.general_terminal g hist).1
  rw [List.length_append,raw_sum_append] at formula
  rw [List.append_assoc] at hist
  have cancel (u v z : List Nat) (h : u++v=u++z) : v=z := by
    induction u with
    | nil => exact h
    | cons _ _ ih => exact ih (List.cons.inj h).2
  have eq := cancel _ _ _ hist
  obtain ⟨v,Q,shape,_,_⟩ := g
  have q : s.Q = v::Q := congrArg Queue.Q shape
  have x : s.x = 1 := congrArg Queue.x shape
  rw [q] at eq
  rw [q,List.headD_cons]
  have cap := w.issued_bound eq
  have len := congrArg List.length eq
  rw [List.length_append,List.length_cons] at len
  have endReg : fibB (s.n+1)+2 = fib (s.n+4) := B_fib (s.n+1)
  unfold register at formula
  unfold register potential at cap
  omega

#print axioms Writes.front_bound
end Bell295
