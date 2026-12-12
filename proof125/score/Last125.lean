import score.FlowBits125
import gscore.Tail

/-!
Lift the retained-front control to a full queue with an arbitrary
unused suffix. We need to know the length of that suffix and all its
newly appended entries. The compressed writer's exponent and parity
bounds are not needed here.
-/
namespace Check295.Pieces
open Bell295 Bell295.Writer Bell295.ExactSum
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000
set_option maxHeartbeats 1500000

def labels (s : Control) : Prop :=
  3 ≤ s.n ∧ s.a = fibB (s.n-1) ∧ s.b = fibB s.n

def concrete (s : Control) (R : List Nat) : Queue := ⟨s.n,s.front++R,s.x⟩

private theorem one_row {s t : Control} {a : List Batch} (h : s.next=some (t,a))
    (hs : labels s) (R : List Nat) :
    labels t ∧ ∃ E, Writes (concrete s R) E (concrete t (R++E)) ∧
      E.length=countMarks a := by
  rcases s with ⟨n,a,b,x,o,f⟩
  simp only [labels] at hs
  obtain ⟨hn,rfl,rfl⟩ := hs
  simp only [Control.next] at h
  split at h
  case isFalse => cases h
  split at h
  next up =>
    cases h
    have w := writeOne (.up n x (f++R) (by omega) up.1)
    rw [List.append_assoc] at w
    refine ⟨⟨?_,?_,?_⟩,_,w,rfl⟩
    · dsimp; omega
    · rfl
    · dsimp; rw [nextF hn]; omega
  split at h
  next pair =>
    cases h
    obtain ⟨E,w,acc⟩ := many ((fibB n-x)/2+1) (f++R) (by omega : 2 ≤ n) pair.1 (by omega)
    rw [List.append_assoc,show x+2*((fibB n-x)/2+1)=x+2+2*((fibB n-x)/2) by omega] at w
    refine ⟨⟨hn,rfl,rfl⟩,_,w,?_⟩
    rw [acc.len]
    simp only [countMarks,sizeOfBatch,ordinary]
    omega
  cases f with
  | nil => cases h
  | cons v vs =>
    simp only [← nextZ hn] at h
    split at h
    next take =>
      rcases take with ⟨rfl,_⟩
      cases h
      have w := writeOne (.take n v (vs++R) (by omega))
      rw [List.append_assoc] at w
      exact ⟨⟨hn,rfl,rfl⟩,_,w,rfl⟩
    split at h
    case isFalse => cases h
    subst x
    split at h
    next small =>
      cases h
      have w := writeOne (.small n v (vs++R) hn small)
      rw [List.append_assoc] at w
      exact ⟨⟨hn,rfl,rfl⟩,_,w,rfl⟩
    split at h
    next mid =>
      cases h
      have w := writeOne (.mid n v (vs++R) hn mid.1 mid.2)
      rw [List.append_assoc] at w
      exact ⟨⟨hn,rfl,rfl⟩,_,w,rfl⟩
    split at h
    next large =>
      cases h
      have w := writeOne (.large n v (vs++R) hn large.1 large.2)
      rw [List.append_assoc] at w
      exact ⟨⟨hn,rfl,rfl⟩,_,w,rfl⟩
    cases h

theorem Flow.concrete_path {s t : Control} {a : List Batch} (h : Flow s t a)
    (hs : labels s) (R : List Nat) :
    labels t ∧ ∃ E, Writes (concrete s R) E (concrete t (R++E)) ∧
      E.length=countMarks a := by
  induction h generalizing R with
  | done =>
    refine ⟨hs,[],?_,rfl⟩
    rw [List.append_nil]
    exact .done _
  | next step _ ih =>
    obtain ⟨mid,F,w,l⟩ := one_row step hs R
    obtain ⟨last,G,path,m⟩ := ih mid (R++F)
    rw [List.append_assoc] at path
    exact ⟨last,_,w.trans path,by rw [List.length_append,l,m,countMarks_append]⟩

/-- A final run of ordinary pairs, an advance to a test, and a large
row. Two of that row's four entries are consumed before the halt.
The combination 35*b+56*a fixes the residue of the consumed sum. -/
def LastPairs (s : Control) (i total k value : Nat) : Prop :=
  let j := (s.b-s.x)/2+1
  let z := 3*s.b+2*s.a+8
  let v := s.front.headD 0
  2 ≤ s.x ∧ s.x+2*j = s.b+2 ∧ k ≤ j ∧ i+2*j+5=total ∧
  s.front.length=1 ∧ z+1 ≤ v ∧ v+2 ≤ 2*z ∧ 35*s.b + 56*s.a = value

instance (s : Control) (i total k value : Nat) :
    Decidable (LastPairs s i total k value) := by unfold LastPairs; infer_instance

def BeforePairs (p : Point) (old : List Nat) (total k value : Nat) : Prop :=
  ∃ t a, Flow (fill p.s old) t a ∧ LastPairs t (p.i+countMarks a) total k value

theorem Piece.before {p q : Point} {a b : List Nat} {c k v : Nat}
    (left : Piece p q a) (right : BeforePairs q b c k v) : BeforePairs p (a++b) c k v := by
  obtain ⟨xs,f,ct,_⟩ := left
  obtain ⟨t,ys,g,ok⟩ := right
  refine ⟨t,xs++ys,?_,?_⟩
  · rw [← fill_add]
    exact (f.fillMore b).trans g
  · rw [countMarks_append,← Nat.add_assoc,ct]
    exact ok

def checkBefore (steps : Nat) (p : Point) (old : List Nat) (c k v : Nat) : Bool :=
  match drive steps (fill p.s old) with
  | none => false
  | some (t,a) => decide (LastPairs t (p.i+countMarks a) c k v)

theorem checked_before (steps : Nat) {p : Point} {old : List Nat} {c k v : Nat}
    (h : checkBefore steps p old c k v = true) : BeforePairs p old c k v := by
  unfold checkBefore at h
  split at h
  · contradiction
  next t a path => exact ⟨t,a,drive_ok path,of_decide_eq_true h⟩

#print axioms Flow.concrete_path
#print axioms checked_before
end Check295.Pieces
