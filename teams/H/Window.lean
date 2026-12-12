import Literal

/- A different finite interpreter for the champion. The left stack has a
   physical end at coordinate -16. The right stack starts at the scanned
   cell. The direction of the last move is never stored. Any attempted
   crossing of the left boundary invalidates the certificate. -/
namespace Audit.Window
set_option autoImplicit false
open Q Move
abbrev Bits := List Bool
structure Frame where
  q : Q
  l : Bits
  r : Bits

def pad : Bits → Side
  | [] => nil
  | b::r => push b (pad r)

def decode (s : Frame) := right s.q (pad s.l) (pad s.r)

def stepF (s : Frame) : Option Frame :=
  if s.q = Z then none else
  match champ s.q (s.r.headD false) with
  | (w,R,q) => some ⟨q,w::s.l,s.r.tail⟩
  | (w,L,q) =>
    match s.l with
    | [] => none
    | b::l => some ⟨q,l,b::w::s.r.tail⟩

def sim : Nat → Frame → Option Frame
  | 0, s => some s
  | n+1, s => (stepF s).bind (sim n)

def Path (s : Frame) (n : Nat) (e : Frame) := sim n s = some e

theorem split_sim (i j : Nat) (s : Frame) :
    sim (i+j) s = (sim i s).bind (sim j) := by
  induction i generalizing s with
  | zero => simp [sim]
  | succ i ih =>
    rw [Nat.succ_add,sim,sim]
    cases stepF s with
    | none => rfl
    | some c => exact ih c

variable {i j : Nat} {s u e : Frame}
theorem Path.join (a : Path s i u) (b : Path u j e) : Path s (i+j) e := by
  unfold Path at a ⊢
  rw [split_sim, a]
  exact b

theorem Path.as (a : Path s i e) (p : i = j) : Path s j e := p ▸ a

def Match (c : Raw) (f : Frame) : Prop :=
  view c = decode f ∧ c.p = (f.l.length : Int)-16

theorem single (a : stepF s = some u) :
    (decode s).q ≠ Z ∧ tick champ (decode s) = decode u ∧
    (u.l.length : Int) = (s.l.length : Int) + shift champ (decode s) := by
  rcases s with ⟨q,l,r⟩
  have hp : pad r 0 = r.headD false := by cases r <;> rfl
  have ht : tail (pad r) = pad r.tail := by cases r <;> rfl
  by_cases hz : q = Z
  · simp [stepF,hz] at a
  simp only [stepF, if_neg hz] at a
  obtain ⟨w,d,z,eq⟩ : ∃ w d z, champ q (r.headD false) = (w,d,z) := ⟨_,_,_,rfl⟩
  rw [eq] at a
  simp only [decode, right, tick, shift, if_neg hz, hp, ht, eq]
  cases d with
  | R =>
    change some (Frame.mk z (w::l) r.tail) = some u at a
    cases Option.some.inj a
    refine ⟨hz,rfl,?_⟩
    simp [delta]
  | L =>
    cases l with
    | nil => contradiction
    | cons b l =>
      change some (Frame.mk z l (b::w::r.tail)) = some u at a
      cases Option.some.inj a
      refine ⟨hz,rfl,?_⟩
      simp [delta] <;> omega

theorem physical {c : Raw} (b : Match c s) (a : Path s i e) :
    Match (run champ i c) e ∧ ∀ j, j < i → (run champ j c).q ≠ Z := by
  unfold Path at a
  induction i generalizing c s with
  | zero =>
    rw [sim, Option.some.injEq] at a
    subst e
    exact ⟨b,fun j h => by omega⟩
  | succ i ih =>
    rw [sim] at a
    cases k : stepF s with
    | none => simp [k] at a
    | some u =>
      rw [k] at a
      obtain ⟨live,v,pos⟩ := single k
      obtain ⟨v0,p0⟩ := b
      have u0 : Match (step champ c) u := by
        unfold Match
        rw [observation, motion, v0, v, pos]
        exact ⟨rfl, by omega⟩
      obtain ⟨e0,before⟩ := ih u0 a
      refine ⟨e0,?_⟩
      intro j hj
      cases j with
      | zero => exact fun hz => live ((congrArg View.q v0).symm.trans hz)
      | succ j => exact before _ (by omega)

def blankF : Frame := ⟨A,List.replicate 16 false,[]⟩
theorem init : Match blank blankF := by
  have zeros (n : Nat) : pad (List.replicate n false) = nil := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,pad,ih]
      funext i
      cases i <;> rfl
  unfold Match blankF decode
  rw [zeros]
  exact ⟨rfl,rfl⟩

def pop : Bits → Nat
  | [] => 0
  | b::l => b.toNat + pop l

theorem plus (u v : Bits) : pop (u++v) = pop u + pop v := by
  induction u with
  | nil => simp [pop]
  | cons b u ih => simp only [List.cons_append,pop,ih,Nat.add_assoc]

theorem pad_pop (l : Bits) (r : Nat) (hr : l.length ≤ r) : count (pad l) r = pop l := by
  induction l generalizing r with
  | nil => exact count_nil r
  | cons b l ih =>
    cases r with
    | zero => simp at hr
    | succ r =>
      change b.toNat + count (pad l) r = b.toNat + pop l
      rw [ih r (by simpa using hr)]

theorem complete (p : Path blankF i e) (hz : e.q = Z) :
    First champ i ∧ Score (run champ i blank) (pop e.l + pop e.r) ∧
    (run champ i blank).p = (e.l.length:Int)-16 ∧
    view (run champ i blank) = decode e := by
  obtain ⟨⟨v,z⟩,live⟩ := physical init p
  refine ⟨⟨(congrArg View.q v).trans hz,live⟩,?_,z,v⟩
  refine ⟨e.l.length+e.r.length,?_⟩
  intro n hn
  have l := pad_pop e.l n (by omega)
  have r := pad_pop e.r (n+1) (by omega)
  rw [count] at r
  rw [v]
  unfold decode population right
  dsimp only
  omega

end Audit.Window
