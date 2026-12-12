import Snapshot
import Line468

/- Bridge from an absolute integer tape to both relative encodings.
   'face' records the previous move and never affects the underlying action.
   Snapshot.lean is generated from the three printed IDs by rebuild.py. -/
namespace RawReview
open Antihydra (Q)

inductive Face where | L | R
structure World where
  cells : Int → Bool
  head : Int
  q : Q
  face : Face

def blank : World := ⟨fun _ => false, 0, .A, .R⟩
def write (s : World) (b : Bool) : Int → Bool := fun i =>
  if i = s.head then b else s.cells i
def move (s : World) : Op → World
  | .L b q => ⟨write s b, s.head-1, q, .L⟩
  | .R b q => ⟨write s b, s.head+1, q, .R⟩
def scan (s : World) := s.cells s.head
def step (M : Table) (s : World) : World :=
  if s.q = .Z then s else move s (M s.q (scan s))
def run (M : Table) : Nat → World → World
  | 0, s => s
  | t+1, s => run M t (step M s)
def halted (M : Table) := ∃ t, (run M t blank).q = .Z

abbrev Tape := Nat → Bool
def west (s : World) : Tape := fun i => s.cells (s.head - i - 1)
def east (s : World) : Tape := fun i => s.cells (s.head + i + 1)
def cons (b : Bool) (r : Tape) : Tape
  | 0 => b
  | k+1 => r k
def drop (r : Tape) : Tape := fun i => r (i+1)

theorem left (s : World) (b : Bool) (q : Q) :
    west (move s (.L b q)) = drop (west s) ∧
    scan (move s (.L b q)) = west s 0 ∧
    east (move s (.L b q)) = cons b (east s) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simp only [west, move, write, drop, if_neg (by omega : s.head - 1 - i - 1 ≠ s.head)]
    congr 1
    omega
  · simp only [scan, move, write, west, if_neg (by omega : s.head - 1 ≠ s.head)]
    simp
  · funext i
    cases i with
    | zero => simp [move, write, east, cons]
    | succ k =>
      simp only [east, move, write, cons, if_neg (by omega : s.head - 1 + (↑(k+1) : Int) + 1 ≠ s.head)]
      congr 1
      omega

theorem right (s : World) (b : Bool) (q : Q) :
    west (move s (.R b q)) = cons b (west s) ∧
    scan (move s (.R b q)) = east s 0 ∧
    east (move s (.R b q)) = drop (east s) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    cases i with
    | zero => simp [move, write, west, cons]
    | succ k =>
      simp only [west, move, write, cons, if_neg (by omega : s.head + 1 - (↑(k+1) : Int) - 1 ≠ s.head)]
      congr 1
      omega
  · simp only [scan, move, write, east, if_neg (by omega : s.head + 1 ≠ s.head)]
    simp
  · funext i
    simp only [east, move, write, drop, if_neg (by omega : s.head + 1 + i + 1 ≠ s.head)]
    congr 1
    omega

def asA (f : Face) (q : Q) (l : Tape) (v : Bool) (r : Tape) : Antihydra.Cfg :=
  match f with
  | .L => .L q (cons v l) r
  | .R => .R q l (cons v r)
def stackT (q : Q) (l r : Tape) : Ternary.Cfg :=
  let go (q : Ternary.Q) := Ternary.Cfg.go l q r
  match q with
  | .A => go .A
  | .B => go .B
  | .C => go .C
  | .D => go .D
  | .E => go .E
  | .F => go .F
  | .Z => .halt
def asT (q : Q) (l : Tape) (v : Bool) (r : Tape) := stackT q l (Ternary.put v r)
def encodeA (s : World) := asA s.face s.q (west s) (scan s) (east s)
def encodeT (s : World) := asT s.q (west s) (scan s) (east s)
def movedA (s : World) : Op → Antihydra.Cfg
  | .L b q => .L q (west s) (Antihydra.push b (east s))
  | .R b q => .R q (Antihydra.push b (west s)) (east s)
def movedT (s : World) : Op → Ternary.Cfg
  | .L b q => asT q (drop (west s)) (west s 0) (Ternary.put b (east s))
  | .R b q => stackT q (Ternary.put b (west s)) (east s)

theorem restore (x : Tape) : cons (x 0) (drop x) = x := by
  funext i
  cases i <;> rfl
theorem consA (b : Bool) (x : Tape) : cons b x = Antihydra.push b x := by
  funext i
  cases i <;> rfl
theorem consT (b : Bool) (x : Tape) : cons b x = Ternary.put b x := by
  funext i
  cases i <;> rfl

theorem moved_A (s : World) (o : Op) : encodeA (move s o) = movedA s o := by
  unfold encodeA
  cases o with
  | L b q =>
    obtain ⟨u,v,w⟩ := left s b q
    rw [u,v,w]
    change Antihydra.Cfg.L q (cons _ _) (cons _ _) = _
    rw [restore,consA]
    rfl
  | R b q =>
    obtain ⟨u,v,w⟩ := right s b q
    rw [u,v,w]
    change Antihydra.Cfg.R q (cons _ _) (cons _ _) = _
    rw [restore,consA]
    rfl

theorem moved_T (s : World) (o : Op) : encodeT (move s o) = movedT s o := by
  unfold encodeT
  cases o with
  | L b q =>
    obtain ⟨u,v,w⟩ := left s b q
    rw [u,v,w,consT]
    rfl
  | R b q =>
    obtain ⟨u,v,w⟩ := right s b q
    rw [u,v,w,consT,asT,← consT (east s 0),restore]
    rfl

theorem step33 (s : World) :
    encodeA (step code33 s) = Antihydra.step (encodeA s) := by
  unfold step
  split
  · rename_i h
    unfold encodeA
    rw [h]
    cases s.face <;> rfl
  · rw [moved_A]
    unfold encodeA
    cases h : s.q <;> cases s.face <;> cases scan s <;> first | rfl | contradiction

theorem step446 (s : World) :
    encodeT (step code446 s) = Ternary.tick Ternary.m446 (encodeT s) := by
  unfold step
  split
  · rename_i h
    unfold encodeT
    rw [h]
    rfl
  · rw [moved_T]
    unfold encodeT
    cases h : s.q <;> cases scan s <;> first | rfl | contradiction

theorem step468 (s : World) :
    encodeT (step code468 s) = Ternary.tick Ternary.m468 (encodeT s) := by
  unfold step
  split
  · rename_i h
    unfold encodeT
    rw [h]
    rfl
  · rw [moved_T]
    unfold encodeT
    cases h : s.q <;> cases scan s <;> first | rfl | contradiction

theorem run33 (t : Nat) (s : World) :
    encodeA (run code33 t s) = Antihydra.run t (encodeA s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [run, ih, step33, Antihydra.run]

theorem runT (M : Table) (m : Ternary.Machine)
    (h : ∀ s, encodeT (step M s) = Ternary.tick m (encodeT s)) (t : Nat) (s : World) :
    encodeT (run M t s) = Ternary.run m t (encodeT s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [run, ih, h, Ternary.run]

theorem blankA : encodeA blank = Antihydra.blank := by
  change Antihydra.Cfg.R .A Antihydra.zero (cons false Antihydra.zero) = _
  rw [consA,Antihydra.zero_zero]
  rfl
theorem blankT : encodeT blank = Ternary.blank := by
  change Ternary.Cfg.go Ternary.nilT .A (Ternary.t0 Ternary.nilT) = _
  rw [Ternary.pad0]
  rfl
theorem stateA (s : World) : Antihydra.state (encodeA s) = s.q := by
  unfold encodeA
  cases s.face <;> rfl
theorem stateT (s : World) : s.q = .Z ↔ encodeT s = .halt := by
  unfold encodeT
  cases s.q <;> simp [asT,stackT]
theorem at33 (t : Nat) : (run code33 t blank).q =
    Antihydra.state (Antihydra.run t Antihydra.blank) := by
  rw [← stateA, run33, blankA]

theorem start33 : halted code33 ↔ ∃ n, Antihydra.credit n < 0 := by
  rw [← Antihydra.halt_iff]
  exact exists_congr fun t => by rw [at33]

theorem exact33 (n : Nat) (h : Antihydra.safe n) (f : Antihydra.credit (n+1) < 0) :
    (run code33 (Antihydra.clock (n+1)) blank).q = .Z ∧
    ∀ t, t < Antihydra.clock (n+1) → (run code33 t blank).q ≠ .Z := by
  obtain ⟨stop,early⟩ := Antihydra.first_failure n h f
  exact ⟨by rw [at33,stop],fun t ht => by rw [at33]; exact early t ht⟩

theorem haltT (M : Table) (m : Ternary.Machine)
    (h : ∀ s, encodeT (step M s) = Ternary.tick m (encodeT s)) :
    halted M ↔ Ternary.Halts m Ternary.blank :=
  exists_congr fun t => by rw [stateT, runT M m h, blankT]

theorem start446 : halted code446 ↔ Ternary.ReachesDiagonal 1 9 :=
  (haltT _ _ step446).trans Ternary.Line446.line446

theorem start468 : halted code468 ↔ Ternary.ReachesDiagonal 4 2 :=
  (haltT _ _ step468).trans Ternary.Line468.line468

#print axioms start33
#print axioms exact33
#print axioms start446
#print axioms start468
end RawReview
