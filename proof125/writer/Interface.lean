import reader.Queue295

/-!
Interface from the full queue to streams of approximate entries.
A mark stores log₂(d+1) and v modulo two. A batch is either one
mark, or a positive number of repetitions of a pair of marks.
-/
namespace Bell295.Writer
set_option autoImplicit false

def seed125 : Queue := ⟨2,[4,12,26,49],6⟩

structure Mark where
  bits : Nat
  odd : Nat
  deriving Repr, DecidableEq

inductive Batch where
  | one (bits odd : Nat)
  | pairs (count odd : Nat)
  deriving Repr, DecidableEq

def pairMarks (u : Nat) : Nat → List Mark
 | 0 => []
 | k+1 => ⟨2,u⟩ :: ⟨1,u⟩ :: pairMarks u k

def Batch.marks : Batch → List Mark
 | .one b u => [⟨b,u⟩]
 | .pairs k u => pairMarks u k

def expand : List Batch → List Mark
 | [] => []
 | b::bs => b.marks ++ expand bs

def Covers (q margin e : Nat) (m : Mark) (v : Nat) : Prop :=
  v % 2 = m.odd ∧
  (2^m.bits-1)*((q-margin)*2^e) ≤ v ∧
  v ≤ (2^m.bits-1)*((q+margin)*2^e)

inductive Matches (q margin : Nat) :
    Nat → List Mark → List Nat → Nat → Prop
  | nil (e : Nat) : Matches q margin e [] [] e
  | cons {e finish : Nat} {m : Mark} {v : Nat} {ms : List Mark} {vs : List Nat} :
      Covers q margin e m v → Matches q margin (e+m.bits) ms vs finish →
      Matches q margin e (m::ms) (v::vs) finish

def Produced (warm : List Nat) (q margin : Nat) (runs : List Batch) : Prop :=
  ∃ (s : Queue) (vs : List Nat) (e : Nat),
    Writes seed125 (warm ++ vs) s ∧ Matches q margin 0 (expand runs) vs e

end Bell295.Writer
