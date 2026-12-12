import writer.Anchor
import score.Prefix295

/-!
The warm row counter determines the length of the huge live queue without
ever evaluating it. At this stage every row has one or two outputs, and
the one-output rows are precisely advances and takes.
-/
namespace Bell295.Leading125
open Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 40000
set_option maxHeartbeats 2000000

def checkpoint : Queue := ⟨18,anchor.cfg.Q,8850⟩

private theorem shape_step {s t : Warm} (h : s.tick = some t) :
    t.cfg.Q.length + 2 + 2*s.rev.length + s.n =
    s.cfg.Q.length + 2*t.rev.length + t.n := by
  rcases s with ⟨n,x,q,f,back,r⟩
  simp only [Warm.tick] at h
  split at h
  · cases h
    simp only [Warm.cfg,List.length_append,List.length_reverse,List.length_cons]
    omega
  split at h
  · cases h
    simp only [Warm.cfg,List.length_append,List.length_reverse,List.length_cons]
    omega
  generalize eq : f ++ back.reverse = total at h
  cases total with
  | nil => contradiction
  | cons v Q =>
    have len := congrArg List.length eq
    simp only [List.length_append,List.length_reverse,List.length_cons] at len
    simp only [List.sum_cons,Nat.add_sub_cancel_left] at h
    split at h
    · cases h
      simp only [Warm.cfg,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
      omega
    split at h
    · cases h
      simp only [Warm.cfg,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
      omega
    contradiction

theorem warm_shape {k : Nat} {s : Warm} (h : warm k = some s) :
    s.cfg.Q.length + 2*k + 2 = 4 + 2*s.rev.length + s.n := by
  induction k generalizing s with
  | zero => cases h; rfl
  | succ k ih =>
    rw [warm] at h
    cases g : warm k with
    | none => rw [g] at h; contradiction
    | some t =>
      rw [g] at h
      have a := ih g
      have b := shape_step (s:=t) h
      omega

private theorem compressed_length {s : Warm} (ok : warm 10252 = some s)
    (hn : s.n=18) (len : s.rev.reverse.length=20480) : s.cfg.Q.length=20476 := by
  have h := warm_shape (k:=10252) (s:=s) ok
  rw [List.length_reverse] at len
  rw [hn,len] at h
  omega

theorem checkpoint_length : checkpoint.Q.length = 20476 := by
  obtain ⟨hs,hn,_,_,len⟩ := anchor_facts
  exact compressed_length (s:=anchor) (some_getD (o:=warm 10252) Warm.start hs) hn len

theorem checkpoint_weight : Weighted seed125 warmOutputs checkpoint 30708 := by
  obtain ⟨e,w⟩ := (show Writes seed125 warmOutputs checkpoint from setup.1).weighted
  have eq := w.ledger.2
  rw [checkpoint_length,anchor_facts.2.2.2.2] at eq
  change 2*e + 18 + 4 = 2*20480 + 20476 + 2 at eq
  have he : e = 30708 := by omega
  subst e
  exact w

-- The forward-only table is shared with teams/G/gscore/Unique.lean.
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

theorem tail_eq {u v w : List Nat} (h : u++v=u++w) : v=w := by
  induction u with
  | nil => exact h
  | cons a u ih => exact ih (List.cons.inj h).2

theorem cancel_path {s t z : Queue} {L R E : List Nat}
    (left : Writes s L t) (whole : Writes s E z) (eq : E = L ++ R) : Writes t R z := by
  induction left generalizing E with
  | done => subst E; exact whole
  | @next s u t a b h _ ih =>
    cases whole with
    | done =>
      have one := h.emission_bound.1
      have len := congrArg List.length eq
      simp only [List.length_nil,List.length_append] at len
      omega
    | next g d =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((view_eq h).symm.trans (view_eq g))
      rw [List.append_assoc] at eq
      exact ih d (tail_eq eq)

theorem post_anchor {s : Queue} {E vs : List Nat}
    (w : Writes seed125 E s)
    (hist : seed125.Q ++ E = (seed125.Q ++ warmOutputs ++ vs) ++ s.Q) :
    Writes checkpoint (vs ++ s.Q) s := by
  simp only [List.append_assoc] at hist
  exact cancel_path (show Writes seed125 warmOutputs checkpoint from setup.1) w (tail_eq hist)

#print axioms checkpoint_weight
#print axioms post_anchor
end Bell295.Leading125
