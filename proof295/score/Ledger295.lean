import Transfer295

/-!
Exact accounting for all emissions, including emissions which are never
read. The proof works at arbitrary queue boundaries and does not refer
to an approximation or a particular numerical reader trajectory.
-/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192

def potential (s : Queue) := fibB (s.n+1) + s.x + s.Q.sum + s.Q.length

/-- Sum of the binary exponents of the output multipliers d+1 in one row.
The one-output rows have one bit. The pair and ordinary special rows
have three bits. The four-output special row has six bits. -/
def rowBits : List Nat → Nat
  | [_] => 1
  | [_,_] => 3
  | [_,_,_,_] => 6
  | _ => 0

inductive Weighted : Queue → List Nat → Queue → Nat → Prop
  | done (s : Queue) : Weighted s [] s 0
  | next {s u t : Queue} {a b : List Nat} {w : Nat}
      (step : Step s a u) (tail : Weighted u b t w) :
      Weighted s (a ++ b) t (rowBits a + w)

theorem Writes.weighted {s t : Queue} {E : List Nat} (trace : Writes s E t) :
    ∃ e, Weighted s E t e := by
  induction trace with
  | done => exact ⟨_,.done _⟩
  | next h _ ih =>
    obtain ⟨w,h'⟩ := ih
    exact ⟨_,.next h h'⟩

theorem Weighted.writes {s t : Queue} {E : List Nat} {e : Nat}
    (trace : Weighted s E t e) : Writes s E t := by
  induction trace with
  | done => exact .done _
  | next h _ ih => exact .next h ih

theorem Step.ledger {s t : Queue} {E : List Nat} (step : Step s E t) :
    potential t = potential s + E.sum + 2*E.length ∧
    2*rowBits E + t.n + s.Q.length = 2*E.length + t.Q.length + s.n := by
  cases step
  all_goals
    simp only [potential,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,
      List.length_append,List.length_cons,List.length_nil]
  case up n x Q hn hx =>
    have f : fibB (n+1+1) = fibB (n+1) + fibB n + 2 := rfl
    omega
  all_goals omega

theorem Weighted.ledger {s t : Queue} {E : List Nat} {e : Nat}
    (trace : Weighted s E t e) :
    potential t = potential s + E.sum + 2*E.length ∧
    2*e + t.n + s.Q.length = 2*E.length + t.Q.length + s.n := by
  induction trace with
  | done => simp [Nat.add_comm]
  | next step _ ih =>
    have head := step.ledger
    rw [raw_sum_append,List.length_append]
    omega

theorem Writes.ledger {s t : Queue} {E : List Nat} (trace : Writes s E t) :
    potential t = potential s + E.sum + 2*E.length := by
  obtain ⟨_,weighted⟩ := trace.weighted
  exact weighted.ledger.1

theorem Weighted.unique {s t : Queue} {E : List Nat} {e f : Nat}
    (a : Weighted s E t e) (b : Weighted s E t f) : e=f := by
  have h := a.ledger.2
  have k := b.ledger.2
  omega

/-- All live entries after the first retain their original values.
An altered first entry must lie strictly below the gate threshold. -/
private def Lineage (s : Queue) (history : List Nat) :=
  ∃ (past : List Nat) (w v : Nat) (Q : List Nat),
    history = past ++ (w::Q) ∧ s.Q = v::Q ∧ (v=w ∨ v < 2*fibB (s.n+2))

private theorem Step.lineage {s t : Queue} {E history : List Nat}
    (step : Step s E t) (h : Lineage s history) : Lineage t (history ++ E) := by
  obtain ⟨past,w,v,L,rfl,current,front⟩ := h
  cases step with
  | up n x Q hn hx =>
    change Q = v::L at current
    subst Q
    change v=w ∨ v < 2*fibB (n+2) at front
    refine ⟨past,w,v,L ++ [upV (v::L) x],?_,rfl,?_⟩
    · rw [List.append_assoc,List.cons_append]
    · change v=w ∨ v < 2*fibB (n+1+2)
      have f : fibB (n+1+2) = fibB (n+2) + fibB (n+1) + 2 := rfl
      omega
  | pair n x Q hn lo hi =>
    change Q = v::L at current
    subst Q
    exact ⟨past,w,v,L ++ [pair1 n x (v::L),pair2 n x (v::L)],
      by rw [List.append_assoc,List.cons_append],rfl,front⟩
  | take n a Q hn =>
    change a::Q = v::L at current
    have av := (List.cons.inj current).1
    have ql := (List.cons.inj current).2
    subst v
    subst L
    obtain ⟨b,R,hR⟩ : ∃ b R, Q ++ [takeV n a Q] = b::R := by
      cases Q <;> exact ⟨_,_,rfl⟩
    refine ⟨past ++ [w],b,b,R,?_,hR,.inl rfl⟩
    simp only [List.append_assoc,List.cons_append,hR,List.nil_append]
  | small n a Q hn hv =>
    change a::Q = v::L at current
    have av := (List.cons.inj current).1
    have ql := (List.cons.inj current).2
    subst v
    subst L
    refine ⟨past,w,a+1,Q ++ [small1 n a Q,small2 n a Q],?_,rfl,.inr ?_⟩
    · rw [List.append_assoc,List.cons_append]
    · change a+1 < 2*fibB (n+2)
      rw [fibB]; omega
  | mid n a Q hn lo hi =>
    change a::Q = v::L at current
    have av := (List.cons.inj current).1
    have ql := (List.cons.inj current).2
    subst v
    subst L
    refine ⟨past,w,a+1,Q ++ [enter1 a Q,exit1 n a Q],?_,rfl,.inr ?_⟩
    · rw [List.append_assoc,List.cons_append]
    · change a+1 < 2*fibB (n+2)
      omega
  | large n a Q hn lo hi =>
    change a::Q = v::L at current
    have av := (List.cons.inj current).1
    have ql := (List.cons.inj current).2
    subst v
    subst L
    refine ⟨past,w,a+1,Q ++ [enter1 a Q,enter2 n a Q,exit2 n a Q,return2 n a Q],
      ?_,rfl,.inr ?_⟩
    · rw [List.append_assoc,List.cons_append]
    · change a+1 < 2*fibB (n+2)
      omega

private theorem Writes.lineage {s t : Queue} {E history : List Nat}
    (trace : Writes s E t) (h : Lineage s history) : Lineage t (history ++ E) := by
  induction trace generalizing history with
  | done => simpa using h
  | next head _ ih => rw [← List.append_assoc]; exact ih (head.lineage h)

theorem Writes.gate_history_from {origin s : Queue} {E : List Nat}
    (trace : Writes origin E s) (vld : Valid origin) (gate : Gate s) :
    ∃ past, origin.Q ++ E = past ++ s.Q := by
  have initial : Lineage origin origin.Q := by
    cases e : origin.Q with
    | nil =>
      have len := vld.2.2.2.1
      rw [e] at len
      change 4 ≤ 0 at len
      omega
    | cons a tail => exact ⟨[],a,a,tail,rfl,e,.inl rfl⟩
  obtain ⟨past,w,v,L,history,current,front⟩ := trace.lineage initial
  obtain ⟨a,Q,eq,_,lo⟩ := gate
  have e : a::Q = v::L := (congrArg Queue.Q eq).symm.trans current
  have av := (List.cons.inj e).1
  have vw : v=w := by omega
  refine ⟨past,?_⟩
  rw [history,current,vw]

theorem Writes.gate_history {s : Queue} {E : List Nat}
    (trace : Writes seed E s) (gate : Gate s) :
    ∃ past, seed.Q ++ E = past ++ s.Q :=
  trace.gate_history_from valid_seed gate

/-- The consumed sum counts the original entries before their successful
zero tests. The formulas are stated additively to avoid truncated subtraction. -/
theorem Weighted.terminal {s : Queue} {E past : List Nat} {e : Nat}
    (trace : Weighted seed E s e) (gate : Gate s)
    (history : seed.Q ++ E = past ++ s.Q) :
    fib (s.n+4) = 8 + past.sum + past.length + E.length ∧
    2*e + (s.n-1) + 4*past.length + 3*(8+past.sum) = 3*fib (s.n+4) ∧
    s.Q.length + past.length = 4 + E.length := by
  have sum := congrArg List.sum history
  rw [raw_sum_append,raw_sum_append] at sum
  change 46 + E.sum = past.sum + s.Q.sum at sum
  have len := congrArg List.length history
  rw [List.length_append,List.length_append] at len
  change 4 + E.length = past.length + s.Q.length at len
  have ⟨first,second⟩ := trace.ledger
  change potential s = 57 + E.sum + 2*E.length at first
  unfold potential at first
  change 2*e + s.n + 4 = 2*E.length + s.Q.length + 1 at second
  obtain ⟨v,Q,eq,hn,_⟩ := gate
  have hx : s.x = 1 := congrArg Queue.x eq
  have f : fibB (s.n+1) + 2 = fib (s.n+4) := B_fib (s.n+1)
  omega

theorem Writes.terminal_ledger {s : Queue} {E : List Nat}
    (trace : Writes seed E s) (gate : Gate s) :
    ∃ past e, seed.Q ++ E = past ++ s.Q ∧ Weighted seed E s e ∧
    fib (s.n+4) = 8 + past.sum + past.length + E.length ∧
    2*e + (s.n-1) + 4*past.length + 3*(8+past.sum) = 3*fib (s.n+4) ∧
    s.Q.length + past.length = 4 + E.length := by
  obtain ⟨past,h⟩ := trace.gate_history gate
  obtain ⟨e,w⟩ := trace.weighted
  exact ⟨past,e,h,w,w.terminal gate h⟩

#print axioms Writes.terminal_ledger
end Bell295
