import writer.Sound
import jumps.Replay295
import jumps.Length295

/-! Short certificates join a deterministic producer and reader.
The missing suffix is tracked by the compositional statement of Piece. -/
namespace Check295.Pieces
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 16384
set_option maxHeartbeats 4000000

deriving instance DecidableEq for Control

def fill (s : Control) (v : List Nat) : Control := {s with front := s.front ++ v}

theorem fill_add (s : Control) (v w : List Nat) : fill (fill s v) w = fill s (v++w) := by
  simp only [fill,List.append_assoc]

theorem step_fill {s t : Control} {bs : List Batch} (step : s.next = some (t,bs))
    (w : List Nat) : (fill s w).next = some (fill t w,bs) := by
  rcases s with ⟨n,a,b,x,p,f⟩
  simp only [fill,Control.next] at step ⊢
  split at step
  case isFalse => contradiction
  next h =>
    rw [if_pos h]
    split at step
    next u =>
      rw [if_pos u]
      cases step
      rfl
    next u =>
      rw [if_neg u]
      split at step
      next z =>
        rw [if_pos z]
        cases step
        rfl
      next z =>
        rw [if_neg z]
        cases f with
        | nil => contradiction
        | cons v vs =>
          simp only [List.cons_append] at step ⊢
          split at step
          next take =>
            rw [if_pos take]
            cases step
            rfl
          next take =>
            rw [if_neg take]
            split at step
            case isFalse => contradiction
            next single =>
              rw [if_pos single]
              split at step
              next small =>
                rw [if_pos small]
                cases step
                rfl
              next small =>
                rw [if_neg small]
                split at step
                next mid =>
                  rw [if_pos mid]
                  cases step
                  rfl
                next mid =>
                  rw [if_neg mid]
                  split at step
                  case isFalse => contradiction
                  next large =>
                    rw [if_pos large]
                    cases step
                    rfl

inductive Flow : Control → Control → List Batch → Prop
| done (s : Control) : Flow s s []
| next {s t u : Control} {a b : List Batch}
    (h : s.next = some (t,a)) (f : Flow t u b) : Flow s u (a++b)

theorem Flow.fillMore {s t : Control} {a : List Batch} (f : Flow s t a) (q : List Nat) :
    Flow (fill s q) (fill t q) a := by
  induction f with
  | done => exact .done _
  | next h _ ih => exact .next (step_fill h q) ih

theorem Flow.trans {s t u : Control} {a b : List Batch} (f : Flow s t a) (g : Flow t u b) :
    Flow s u (a++b) := by
  induction f with
  | done => exact g
  | next h _ ih =>
    rw [List.append_assoc]
    exact .next h (ih g)

theorem Flow.produces {s t : Control} {a : List Batch} (f : Flow s t a) :
    ∃ k, produce k s = some a := by
  induction f with
  | done => exact ⟨0,rfl⟩
  | next h _ ih =>
    obtain ⟨k,ok⟩ := ih
    refine ⟨k+1,?_⟩
    simp only [produce,h,Option.bind_eq_bind,Option.bind,ok,pure,Option.pure_def]

def drive : Nat → Control → Option (Control × List Batch)
| 0,s => some (s,[])
| k+1,s => match s.next with
  | none => none
  | some (t,a) => match drive k t with
    | none => none
    | some (u,b) => some (u,a++b)

theorem drive_ok {k : Nat} {s t : Control} {a : List Batch} (h : drive k s = some (t,a)) :
    Flow s t a := by
  induction k generalizing s t a with
  | zero =>
    simp only [drive,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact .done _
  | succ k ih =>
    rw [drive] at h
    split at h
    · contradiction
    next u b step =>
      split at h
      · contradiction
      next w c later =>
        cases h
        exact .next step (ih later)

structure Point where
  s : Control
  r : Result
  i : Nat

def Piece (p q : Point) (old : List Nat) : Prop :=
  ∃ a, Flow (fill p.s old) q.s a ∧ p.i + countMarks a = q.i ∧ replay a p.r = q.r

def check (k : Nat) (p q : Point) (old : List Nat) : Bool :=
  match drive k (fill p.s old) with
  | none => false
  | some (t,a) => decide (t = q.s ∧ p.i + countMarks a = q.i ∧ replay a p.r = q.r)

theorem checked (k : Nat) {p q : Point} {old : List Nat}
    (h : check k p q old = true) : Piece p q old := by
  unfold check at h
  split at h
  · contradiction
  next t a path =>
    obtain ⟨finish,cnt,read⟩ := of_decide_eq_true h
    subst t
    exact ⟨a,drive_ok path,cnt,read⟩

theorem replay_cat (a b : List Batch) (r : Result) :
    replay (a++b) r = replay b (replay a r) := by
  induction a generalizing r with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append,replay,ih]

theorem Piece.trans {p q r : Point} {a b : List Nat}
    (l : Piece p q a) (h : Piece q r b) : Piece p r (a++b) := by
  obtain ⟨xs,f,c,g⟩ := l
  obtain ⟨ys,i,d,j⟩ := h
  refine ⟨xs++ys,?_,?_,?_⟩
  · rw [← fill_add]
    exact (f.fillMore b).trans i
  · rw [countMarks_append,← Nat.add_assoc,c,d]
  · rw [replay_cat,g,j]

#print axioms checked
#print axioms Piece.trans
end Check295.Pieces
