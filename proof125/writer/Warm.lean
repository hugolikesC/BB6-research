import writer.Interface

/-! Generate the exact initial entries up to a row boundary on the queue. -/
namespace Bell295.Writer
set_option autoImplicit false

theorem sumCat (f r : List Nat) : (f++r).sum=f.sum+r.sum := by
  induction f with
  | nil => simp
  | cons v f ih => simp [ih,Nat.add_assoc]

theorem concat {s t u : Queue} {xs ys : List Nat}
    (p : Writes s xs t) (q : Writes t ys u) : Writes s (xs ++ ys) u := by
  induction p with
  | done => exact q
  | next h _ ih =>
    rw [List.append_assoc]
    exact .next h (ih q)

theorem writeOne {s t : Queue} {xs : List Nat} (st : Step s xs t) :
    Writes s xs t := by
  simpa using Writes.next st (Writes.done t)

structure Warm where
  n : Nat
  x : Nat
  q : Nat
  front : List Nat
  back : List Nat
  rev : List Nat
  deriving Repr

def Warm.cfg (s : Warm) : Queue := ⟨s.n,s.front ++ s.back.reverse,s.x⟩

def Warm.good (s : Warm) : Prop :=
  Writes seed125 s.rev.reverse s.cfg ∧ s.q = (s.front ++ s.back.reverse).sum

def Warm.start : Warm := ⟨2,6,91,[4,12,26,49],[],[]⟩

def Warm.tick (s : Warm) : Option Warm :=
  let b := fibB s.n
  if 1 ≤ s.n ∧ b+2 ≤ s.x then
    let v := s.q + s.x - 1
    some ⟨s.n+1,s.x-b-1,s.q+v,s.front,v::s.back,v::s.rev⟩
  else if 2 ≤ s.n ∧ 2 ≤ s.x ∧ s.x ≤ b then
    let v := 3*s.q+b+s.x-3
    let w := s.q+v+s.x+fibB (s.n-1)+2
    some ⟨s.n,s.x+2,s.q+v+w,s.front,w::v::s.back,w::v::s.rev⟩
  else match s.front ++ s.back.reverse with
    | [] => none
    | v::Q =>
      if 2 ≤ s.n ∧ s.x=b+1 then
        let w := s.q+fibB (s.n+2)
        some ⟨s.n,v+b+3,s.q-v+w,Q,[w],w::s.rev⟩
      else if 3 ≤ s.n ∧ s.x=1 ∧ v<b then
        let w := 3*(s.q-v)+b+v-2
        let y := (s.q+1)+w+fibB (s.n-1)+2
        some ⟨s.n,2,s.q+1+w+y,(v+1)::Q,[y,w],y::w::s.rev⟩
      else none

def warm : Nat → Option Warm
 | 0 => some Warm.start
 | k+1 => (warm k).bind Warm.tick

theorem Warm.tick_good {s t : Warm} (h : s.good) (st : s.tick = some t) :
    t.good := by
  rcases s with ⟨n,x,q,f,back,r⟩
  obtain ⟨path,hq⟩ := h
  change q=(f ++ back.reverse).sum at hq
  subst q
  change Writes seed125 r.reverse ⟨n,f ++ back.reverse,x⟩ at path
  simp only [Warm.tick] at st
  split at st
  next u =>
    cases st
    constructor
    · simpa [Warm.cfg,upV] using concat path (writeOne (Step.up n x (f ++ back.reverse) u.1 u.2))
    · simp [sumCat,Nat.add_assoc]
  split at st
  next u =>
    cases st
    constructor
    · simpa [Warm.cfg,pair1,pair2] using
        concat path (writeOne (Step.pair n x (f ++ back.reverse) u.1 u.2.1 u.2.2))
    · simp only [List.reverse_cons,sumCat,List.sum_cons,List.sum_nil]
      omega
  generalize hh : f ++ back.reverse = total at path st
  cases total with
  | nil => contradiction
  | cons v Q =>
    simp only [List.sum_cons,Nat.add_sub_cancel_left] at st
    split at st
    next u =>
      rcases u with ⟨hn,rfl⟩
      cases st
      constructor
      · simpa [Warm.cfg,takeV] using concat path (writeOne (Step.take n v Q hn))
      · simp [sumCat,Nat.add_assoc]
    split at st
    next u =>
      rcases u with ⟨hn,rfl,hv⟩
      have hq : v + Q.sum + 1 = v+1 + Q.sum := by omega
      rw [hq] at st
      cases st
      constructor
      · simpa [Warm.cfg,small1,small2] using concat path (writeOne (Step.small n v Q hn hv))
      · simp [sumCat]
        omega
    contradiction

theorem warm_good {k : Nat} {s : Warm} (h : warm k = some s) : s.good := by
  induction k generalizing s with
  | zero =>
    simp only [warm,Option.some.injEq] at h
    subst s
    exact ⟨Writes.done seed125,rfl⟩
  | succ k ih =>
    simp only [warm] at h
    cases g : warm k with
    | none => rw [g] at h; contradiction
    | some t =>
      rw [g] at h
      exact Warm.tick_good (ih g) h

end Bell295.Writer
