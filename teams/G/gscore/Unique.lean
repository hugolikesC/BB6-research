import score.Prefix295

/-! Any two valid emission paths from the same queue agree up to
the end of the shorter one. The comparison may cut inside a row. -/
namespace Bell295.ExactSum
set_option autoImplicit false

-- This total function is used only in the forward direction, on a
-- proved Step. It need not classify an omitted boundary strip.
private def view (s : Queue) : List Nat × Queue :=
  let n := s.n
  let x := s.x
  let Q := s.Q
  let v := Q.headD 0
  let R := Q.tail
  if fibB n+2 ≤ x then
    let E := [upV Q x]
    (E,⟨n+1,Q ++ E,x-fibB n-1⟩)
  else if x = fibB n+1 then
    let E := [takeV n v R]
    (E,⟨n,R ++ E,v+fibB n+3⟩)
  else if 2 ≤ x then
    let E := [pair1 n x Q,pair2 n x Q]
    (E,⟨n,Q ++ E,x+2⟩)
  else if v < fibB n then
    let E := [small1 n v R,small2 n v R]
    (E,⟨n,(v+1)::(R ++ E),2⟩)
  else if v < fibB (n+2) then
    let E := [enter1 v R,exit1 n v R]
    (E,⟨n,(v+1)::(R ++ E),2⟩)
  else
    let E := [enter1 v R,enter2 n v R,exit2 n v R,return2 n v R]
    (E,⟨n,(v+1)::(R ++ E),4⟩)

private theorem view_eq {s t : Queue} {E : List Nat} (h : Step s E t) :
    view s = (E,t) := by
  cases h with
  | up n x Q hn hx => simp [view,hx]
  | take n v Q hn =>
    simp only [view,List.headD_cons,List.tail_cons]
    rw [if_neg (by omega),if_pos trivial]
  | pair n x Q hn lo hi =>
    simp only [view]
    rw [if_neg (by omega),if_neg (by omega),if_pos lo]
  | small n v Q hn hv =>
    have := B_lower n
    simp only [view,List.headD_cons,List.tail_cons]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hv]
  | mid n v Q hn lo hi =>
    have := B_lower n
    simp only [view,List.headD_cons,List.tail_cons]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega)]
  | large n v Q hn lo hi =>
    have := B_lower n
    have : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
    simp only [view,List.headD_cons,List.tail_cons]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]

theorem writes_prefix {s t u : Queue} {E F : List Nat}
    (left : Writes s E t) (right : Writes s F u) (h : E.length ≤ F.length) :
    ∃ R, F = E ++ R := by
  induction left generalizing u F with
  | done => exact ⟨_,rfl⟩
  | @next s a t x y head _ ih =>
    cases right with
    | done =>
      have lo := head.emission_bound.1
      rw [List.length_append,List.length_nil] at h
      omega
    | next other tail =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((view_eq head).symm.trans (view_eq other))
      rw [List.length_append,List.length_append] at h
      obtain ⟨R,e⟩ := ih tail (by omega)
      exact ⟨R,by rw [e,List.append_assoc]⟩

private theorem same_take (X Y : List Nat) : (X++Y).take X.length = X := by
  induction X with
  | nil => rfl
  | cons a X ih => simp only [List.cons_append,List.length_cons,List.take_succ_cons,ih]

theorem writes_agree {s t u : Queue} {A B C D : List Nat}
    (left : Writes s (A++B) t) (right : Writes s (C++D) u)
    (same : A.length = C.length) (short : B.length ≤ D.length) :
    A = C := by
  obtain ⟨R,h⟩ := writes_prefix left right
    (by rw [List.length_append,List.length_append]; omega)
  rw [List.append_assoc] at h
  have e := congrArg (List.take C.length) h
  rw [same_take,← same,same_take] at e
  exact e.symm

#print axioms writes_agree
end Bell295.ExactSum
