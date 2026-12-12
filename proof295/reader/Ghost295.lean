import reader.Valid295
/-!
An auxiliary queue consumes and increments entries but never appends anything.
During a certified writer prefix it is the real queue followed by the exact
remaining emissions. Afterwards it is a prefix of the real queue.
-/
namespace Bell295
set_option autoImplicit false

def extend (s : Queue) (R : List Nat) : Queue := ⟨s.n,s.Q ++ R,s.x⟩

@[simp] theorem extend_nil (s : Queue) : extend s [] = s := by simp [extend]

theorem extend_concat (s : Queue) (R T : List Nat) :
    extend (extend s R) T = extend s (R ++ T) := by simp [extend]

def Clear (n v : Nat) :=
  v < fibB n ∨
  (fibB n + 2 ≤ v ∧ v+2 ≤ fibB (n+2)) ∨
  (fibB (n+2) + 1 ≤ v ∧ v+2 ≤ 2*fibB (n+2))

def reset (n v : Nat) := if fibB (n+2) < v then 4 else 2

inductive GhostStep : Queue → Queue → Prop
  | up (n x : Nat) (Q : List Nat) (hn : 1 ≤ n) (hx : fibB n + 2 ≤ x) :
      GhostStep ⟨n,Q,x⟩ ⟨n+1,Q,x-fibB n-1⟩
  | take (n v : Nat) (Q : List Nat) (hn : 2 ≤ n) :
      GhostStep ⟨n,v::Q,fibB n+1⟩ ⟨n,Q,v+fibB n+3⟩
  | pair (n x : Nat) (Q : List Nat) (hn : 2 ≤ n) (lo : 2 ≤ x) (hi : x ≤ fibB n) :
      GhostStep ⟨n,Q,x⟩ ⟨n,Q,x+2⟩
  | test (n v : Nat) (Q : List Nat) (hn : 3 ≤ n) (clear : Clear n v) :
      GhostStep ⟨n,v::Q,1⟩ ⟨n,(v+1)::Q,reset n v⟩

inductive GhostHalt : Queue → Prop
  | stop {s : Queue} (g : Gate s) : GhostHalt s
  | prev {s t : Queue} (h : GhostStep s t) (r : GhostHalt t) : GhostHalt s

theorem Step.project {s t : Queue} {out : List Nat} (h : Step s out t) (R : List Nat) :
    GhostStep (extend s (out ++ R)) (extend t R) := by
  cases h with
  | up n x Q hn hx =>
    simp only [extend,List.append_assoc]
    exact .up _ _ _ hn hx
  | take n v Q hn =>
    simp only [extend,List.append_assoc,List.cons_append]
    exact .take _ _ _ hn
  | pair n x Q hn lo hi =>
    simp only [extend,List.append_assoc]
    exact .pair _ _ _ hn lo hi
  | small n v Q hn hv =>
    have e : reset n v = 2 := by
      have le : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
      exact if_neg (by omega)
    simp only [extend,List.append_assoc,List.cons_append]
    rw [← e]
    exact .test _ _ _ hn (.inl hv)
  | mid n v Q hn lo hi =>
    have e : reset n v = 2 := if_neg (by omega)
    simp only [extend,List.append_assoc,List.cons_append]
    -- Keep the literal output formulas unchanged.
    simpa only [e] using (GhostStep.test n v
      (Q ++ ([enter1 v Q,exit1 n v Q] ++ R)) hn (.inr (.inl ⟨lo,hi⟩)))
  | large n v Q hn lo hi =>
    have e : reset n v = 4 := if_pos (by omega)
    simp only [extend,List.append_assoc,List.cons_append]
    simpa only [e] using (GhostStep.test n v
      (Q ++ ([enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q] ++ R)) hn
        (.inr (.inr ⟨lo,hi⟩)))

theorem GhostStep.extendBoth {s t : Queue} (h : GhostStep s t) (R : List Nat) :
    GhostStep (extend s R) (extend t R) := by
  cases h with
  | up n x Q hn hx => exact .up n x (Q ++ R) hn hx
  | take n v Q hn => exact .take n v (Q ++ R) hn
  | pair n x Q hn lo hi => exact .pair n x (Q ++ R) hn lo hi
  | test n v Q hn clear => exact .test n v (Q ++ R) hn clear

theorem GhostStep.realize {s t : Queue} (h : GhostStep s t) :
    ∃ E, Step s E (extend t E) := by
  cases h with
  | up n x Q hn hx => exact ⟨_,.up n x Q hn hx⟩
  | take n v Q hn => exact ⟨_,.take n v Q hn⟩
  | pair n x Q hn lo hi => exact ⟨_,.pair n x Q hn lo hi⟩
  | test n v Q hn clear =>
    rcases clear with h|⟨l,r⟩|⟨l,r⟩
    · have le : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
      rw [show reset n v = 2 by exact if_neg (by omega)]
      exact ⟨_,.small n v Q hn h⟩
    · rw [show reset n v = 2 by exact if_neg (by omega)]
      exact ⟨_,.mid n v Q hn l r⟩
    · rw [show reset n v = 4 by exact if_pos (by omega)]
      exact ⟨_,.large n v Q hn l r⟩

-- A functional dispatch used only to prove uniqueness. Certain exceptional
-- values have no GhostStep derivation even if this function returns a value.
private def view (s : Queue) : Option Queue :=
  let v := s.Q.headD 0
  if fibB s.n+2 ≤ s.x then some ⟨s.n+1,s.Q,s.x-fibB s.n-1⟩
  else if s.x = fibB s.n+1 then some ⟨s.n,s.Q.tail,v+fibB s.n+3⟩
  else if 2 ≤ s.x then some ⟨s.n,s.Q,s.x+2⟩
  else if 2*fibB (s.n+2) ≤ v then none
  else some ⟨s.n,(v+1)::s.Q.tail,reset s.n v⟩

private theorem GhostStep.view_some {s t : Queue} (h : GhostStep s t) :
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

private theorem Gate.view_none {s : Queue} (g : Gate s) : view s = none := by
  rcases s with ⟨n,L,x⟩
  rcases g with ⟨v,Q,e,hn,hv⟩
  simp only [Queue.mk.injEq] at e
  obtain ⟨_,rfl,rfl⟩ := e
  change 3 ≤ n at hn
  change 2*fibB (n+2) ≤ v at hv
  have u := B_lower n
  simp only [view,List.headD_cons]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hv]

theorem GhostStep.forward {s t : Queue} (h : GhostStep s t) (stop : GhostHalt s) :
    GhostHalt t := by
  cases stop with
  | stop g =>
    have eq := g.view_none.symm.trans h.view_some
    contradiction
  | prev k r =>
    rw [Option.some.inj (h.view_some.symm.trans k.view_some)]
    exact r

theorem Writes.forward {s t : Queue} {E : List Nat} (w : Writes s E t)
    (stop : GhostHalt (extend s E)) : GhostHalt t := by
  induction w with
  | done => simpa only [extend_nil] using stop
  | next h _ ih => exact ih ((h.project _).forward stop)

theorem Gate.extend_right {s : Queue} (g : Gate s) (R : List Nat) : Gate (extend s R) := by
  rcases s with ⟨n,L,x⟩
  rcases g with ⟨v,Q,e,hn,hv⟩
  simp only [Queue.mk.injEq] at e
  obtain ⟨_,rfl,rfl⟩ := e
  exact ⟨v,Q ++ R,rfl,hn,hv⟩

theorem GhostHalt.realize {s : Queue} (stop : GhostHalt s) (R : List Nat) :
    ∃ E t, Writes (extend s R) E t ∧ Gate t := by
  induction stop generalizing R with
  | stop g => exact ⟨[],_,.done _,g.extend_right R⟩
  | prev h _ ih =>
    obtain ⟨E,st⟩ := (h.extendBoth R).realize
    rw [extend_concat] at st
    obtain ⟨F,t,tail,gate⟩ := ih (R ++ E)
    exact ⟨E ++ F,t,.next st tail,gate⟩

theorem Writes.transfer {s t : Queue} {E : List Nat} (w : Writes s E t)
    (stop : GhostHalt (extend s E)) : ∃ F u, Writes s (E ++ F) u ∧ Gate u := by
  obtain ⟨F,u,tail,gate⟩ := (w.forward stop).realize []
  rw [extend_nil] at tail
  exact ⟨F,u,w.trans tail,gate⟩
end Bell295
