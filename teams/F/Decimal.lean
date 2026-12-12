import Std
/-!
  Exact arithmetic for the blank run of
    1RB0RD_1RC1RZ_1LD0RF_1RA0LE_0LD1RC_0RE1RA
  and for its base-eight sibling with F0=1LE.
  Stand-alone, with raw tape semantics. A side is a stream with the nearest
  cell first. The direction says which side contains the current cell.
-/
namespace DecCounter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
abbrev Side := Nat → Bool
def blankSide : Side := fun _ => false
def put (b : Bool) (s : Side) : Side
 | 0 => b
 | n+1 => s n
def drop (s : Side) : Side := fun n => s (n+1)
def tag : List Bool → Side → Side
 | [], s => s
 | b::x, s => put b (tag x s)
local notation "o" => false
local notation "i" => true

inductive State where | A | B | C | D | E | F | Z
  deriving DecidableEq
inductive Dir where | L | R
open State Dir

structure Conf where
  l : Side
  d : Dir
  q : State
  r : Side

inductive Mode where | dec | oct
open Mode

def rule (m : Mode) : State → Bool → Option (Bool × Dir × State)
 | A,o => some (i,R,B)
 | A,i => some (o,R,D)
 | B,o => some (i,R,C)
 | B,i => some (i,R,Z)
 | C,o => some (i,L,D)
 | C,i => some (o,R,F)
 | D,o => some (i,R,A)
 | D,i => some (o,L,E)
 | E,o => some (o,L,D)
 | E,i => some (i,R,C)
 | F,o => match m with | dec => some (o,R,E) | oct => some (i,L,E)
 | F,i => some (i,R,A)
 | Z,_ => none

def step (m : Mode) (c : Conf) : Option Conf :=
 let (b,l,r) := match c.d with
   | L => (c.l 0,drop c.l,c.r)
   | R => (c.r 0,c.l,drop c.r)
 match rule m c.q b with
 | none => none
 | some (w,L,q) => some ⟨l,L,q,put w r⟩
 | some (w,R,q) => some ⟨put w l,R,q,r⟩

def run (m : Mode) : Nat → Conf → Option Conf
 | 0,c => some c
 | n+1,c => (step m c).bind (run m n)

def Goes (m : Mode) (a : Conf) (n : Nat) (b : Conf) := run m n a = some b

theorem split (m : Mode) (k n : Nat) (a : Conf) :
    run m (k+n) a = (run m k a).bind (run m n) := by
  induction k generalizing a with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_add, run, run]
    cases step m a with
    | none => rfl
    | some b => exact ih b

theorem Goes.join {m : Mode} {a b c : Conf} {n k : Nat} (p : Goes m a n b)
    (r : Goes m b k c) : Goes m a (n+k) c := by
  unfold Goes at *
  rw [split, p]
  exact r

theorem Goes.cost {m : Mode} {a b : Conf} {n k : Nat} (p : Goes m a n b)
    (h : n = k) : Goes m a k b := h ▸ p

theorem Goes.alive {m : Mode} {a b : Conf} {n : Nat} (p : Goes m a n b)
    {k : Nat} (lt : k < n) {c : Conf} (h : run m k a = some c) : c.q ≠ Z := by
  intro ez
  have e : step m c = none := by
    cases c with | mk l d q r => cases d <;> simp_all [step,rule]
  unfold Goes at p
  rw [show n = k + (n-k-1+1) by omega,split,h] at p
  change run m (n-k-1+1) c = some b at p
  rw [run,e] at p
  contradiction

def start : Conf := ⟨blankSide,R,A,blankSide⟩
def cross (l r : Side) : Conf := ⟨l,R,C,r⟩
def back (l r : Side) : Conf := ⟨l,L,D,r⟩
def up (l r : Side) : Conf := ⟨put i l,R,A,r⟩
def done (l r : Side) : Conf := ⟨put i l,L,D,r⟩
def triple (s : Side) := tag [i,i,i] s
def trail : Nat → Side → Side
 | 0,r => r
 | n+1,r => tag [i,i,o,o] (trail n r)
def temp : Nat → Side → Side
 | 0,l => l
 | n+1,l => tag [i,i,i,o] (temp n l)
def undo : Nat → Side → Side
 | 0,r => r
 | n+1,r => tag [o,o,i,i] (undo n r)

theorem tempPush (n : Nat) (l : Side) :
    temp n (tag [i,i,i,o] l) = temp (n+1) l := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (tag [i,i,i,o]) ih

theorem undoPush (n : Nat) (r : Side) :
    undo n (tag [o,o,i,i] r) = undo (n+1) r := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (tag [o,o,i,i]) ih

theorem goRight (m : Mode) (n : Nat) (l r : Side) :
    Goes m (cross l (trail n r)) (4*n) (cross (temp n l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have a : Goes m (cross l (trail (n+1) r)) 4 (cross (tag [i,i,i,o] l) (trail n r)) := by rfl
    have b := a.join (ih _)
    rw [tempPush] at b
    exact b.cost (by omega)

theorem goLeft (m : Mode) (n : Nat) (l r : Side) :
    Goes m (back (temp n l) r) (8*n) (back l (undo n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have a : Goes m (back (temp (n+1) l) r) 8 (back (temp n l) (tag [o,o,i,i] r)) := by rfl
    have b := a.join (ih _)
    rw [undoPush] at b
    exact b.cost (by omega)

theorem regroup (n : Nat) (r : Side) :
    undo (n+1) r = tag [o,o] (trail n (tag [i,i] r)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (tag [o,o,i,i]) ih

def edge (n : Nat) (r : Side) := back blankSide (tag [o,o] (trail n r))
def phase (n : Nat) (w : Side) := edge n (tag [o,o] w)
def mid (n : Nat) (w : Side) := edge n (tag [i,i,i,o] w)
def lane (n : Nat) := temp n (triple blankSide)

theorem fwd (m : Mode) (n : Nat) (r : Side) :
    Goes m (edge n r) (3+4*n) (cross (lane n) r) := by
  have a : Goes m (edge n r) 3 (cross (triple blankSide) (trail n r)) := by rfl
  exact a.join (goRight m n _ _)

theorem rev (m : Mode) (n : Nat) (r : Side) :
    Goes m (back (lane n) r) (8*n+8) (edge n (tag [i,i] r)) := by
  have a : Goes m (back (triple blankSide) (undo n r)) 8
      (back blankSide (undo (n+1) r)) := by rfl
  rw [regroup] at a
  exact (goLeft m n _ _).join a

theorem first (m : Mode) (n : Nat) (w : Side) :
    Goes m (phase n w) (12*n+12) (mid n w) := by
  have a : Goes m (cross (lane n) (tag [o,o] w)) 1 (back (lane n) (tag [i,o] w)) := by rfl
  exact (((fwd m n _).join a).join (rev m n _)).cost (by omega)

theorem trailPush (n : Nat) (r : Side) :
    trail n (tag [i,i,o,o] r) = trail (n+1) r := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (tag [i,i,o,o]) ih

theorem pair (m : Mode) (n t : Nat) (w x : Side)
    (tick : ∀ l, Goes m (up l w) t (done l x)) :
    Goes m (phase n w) (24*n+31+t) (phase (n+1) x) := by
  let l := tag [o,i,o] (lane n)
  have a : Goes m (cross (lane n) (tag [i,i,i,o] w)) 4 (up l w) := by rfl
  have b : Goes m (done l x) 4 (back (lane n) (tag [o,o,o,o] x)) := by rfl
  have c := ((((first m n w).join (fwd m n _)).join a).join (tick l)).join b
  have last : edge n (tag [i,i] (tag [o,o,o,o] x)) = phase (n+1) x := by
    exact congrArg (fun w => back blankSide (tag [o,o] w)) (trailPush n (tag [o,o] x))
  rw [← last]
  exact (c.join (rev m n _)).cost (by omega)

theorem pad : put o blankSide = blankSide := by
  funext n; cases n <;> rfl

theorem initial (m : Mode) : Goes m start 72 (phase 2 (triple blankSide)) := by
  rfl
end DecCounter

namespace DecCounter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open State Dir Mode
local notation "o" => false
local notation "i" => true

/-- Counter words are little endian, padded on the high end by an
    infinite stream of copies of the digit encoded by all zero bits. -/
structure Device (m : Mode) (Item : Type) where
  encode : List Item → Side
  advance : List Item → List Item
  lag : List Item → Nat
  init : List Item
  startWord : encode init = triple blankSide
  tick : ∀ w l, Goes m (up l (encode w)) (lag w) (done l (encode (advance w)))

variable {m : Mode} {I : Type}
def devices (d : Device m I) : Nat → List I
 | 0 => d.init
 | n+1 => d.advance (devices d n)

def clock (d : Device m I) : Nat → Nat
 | 0 => 72
 | n+1 => clock d n + (24*(n+2)+31+d.lag (devices d n))

theorem schedule (d : Device m I) (n : Nat) :
    Goes m start (clock d n) (phase (n+2) (d.encode (devices d n))) := by
  induction n with
  | zero =>
    rw [devices, d.startWord]
    exact initial m
  | succ n ih => exact ih.join (pair m (n+2) _ _ _ (d.tick _))

theorem forever (d : Device m I) (t : Nat) (c : Conf) (h : run m t start = some c) :
    c.q ≠ Z := by
  have lb (n : Nat) : n < clock d n := by
    induction n with
    | zero => rw [clock]; decide
    | succ n ih =>
      rw [clock]
      omega
  exact (schedule d t).alive (lb t) h

namespace Seven
inductive Digit where | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9
open Digit
def code : Digit → List Bool
 | d0 => [i,i,i,i,i,i,o]
 | d1 => [o,o,i,i,i,i,o]
 | d2 => [i,i,o,o,o,o,o]
 | d3 => [o,o,o,o,o,o,o]
 | d4 => [i,i,i,o,o,o,o]
 | d5 => [o,o,i,o,o,o,o]
 | d6 => [i,i,o,o,i,i,i]
 | d7 => [o,o,o,o,i,i,i]
 | d8 => [i,i,i,o,i,i,i]
 | d9 => [o,o,i,o,i,i,i]
def encode : List Digit → Side
 | [] => blankSide
 | x::w => tag (code x) (encode w)
def advance : List Digit → List Digit
 | [] => [d4]
 | d0::w => d1::w
 | d1::w => d2::w
 | d2::w => d3::w
 | d3::w => d4::w
 | d4::w => d5::w
 | d5::w => d6::w
 | d6::w => d7::w
 | d7::w => d8::w
 | d8::w => d9::w
 | d9::w => d0::advance w
def lag : List Digit → Nat
 | [] => 9
 | d0::_ => 3
 | d1::_ => 15
 | d2::_ => 3
 | d3::_ => 9
 | d4::_ => 3
 | d5::_ => 23
 | d6::_ => 3
 | d7::_ => 9
 | d8::_ => 3
 | d9::w => 30 + lag w

theorem filled : encode [d3] = blankSide := by
  change tag [o,o,o,o,o,o,o] blankSide = blankSide
  simp [tag,pad]

theorem digitStart : encode [d4] = triple blankSide := by
  change tag [i,i,i,o,o,o,o] blankSide = triple blankSide
  simp [tag,pad,triple]

theorem tick (w : List Digit) (l : Side) :
    Goes dec (up l (encode w)) (lag w) (done l (encode (advance w))) := by
  induction w generalizing l with
  | nil =>
    have c : Goes dec (up l (encode [d3])) 9 (done l (encode [d4])) := by rfl
    rw [filled] at c
    exact c
  | cons hd w ih =>
    cases hd with
    | d0 => rfl
    | d1 => rfl
    | d2 => rfl
    | d3 => rfl
    | d4 => rfl
    | d5 => rfl
    | d6 => rfl
    | d7 => rfl
    | d8 => rfl
    | d9 =>
      let z := tag [o,i,o,o,i,i] (put i l)
      have p : Goes dec (up l (encode (d9::w))) 7 (up z (encode w)) := by rfl
      have q : Goes dec (done z (encode (advance w))) 23
          (done l (encode (d0::advance w))) := by rfl
      have k := (p.join (ih z)).join q
      rw [advance,lag]
      exact k.cost (by omega)

def device : Device dec Digit := ⟨encode,advance,lag,[d4],digitStart,tick⟩
theorem exactTicks (n : Nat) :
    run dec (clock device n) start = some (phase (n+2) (encode (devices device n))) :=
  schedule device n

theorem neverHalts (t : Nat) (c : Conf) (h : run dec t start = some c) : c.q ≠ Z :=
  forever device t c h
#print axioms exactTicks
#print axioms neverHalts
end Seven

namespace Four
inductive Digit where | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7
open Digit
def code : Digit → List Bool
 | d0 => [i,i,o,o]
 | d1 => [o,o,o,o]
 | d2 => [i,i,i,o]
 | d3 => [o,o,i,o]
 | d4 => [i,i,o,i]
 | d5 => [o,o,o,i]
 | d6 => [i,i,i,i]
 | d7 => [o,o,i,i]
def encode : List Digit → Side
 | [] => blankSide
 | x::w => tag (code x) (encode w)
def advance : List Digit → List Digit
 | [] => [d2]
 | d0::w => d1::w
 | d1::w => d2::w
 | d2::w => d3::w
 | d3::w => d4::w
 | d4::w => d5::w
 | d5::w => d6::w
 | d6::w => d7::w
 | d7::w => d0::advance w
def lag : List Digit → Nat
 | [] => 9
 | d0::_ => 3
 | d1::_ => 9
 | d2::_ => 3
 | d3::_ => 11
 | d4::_ => 3
 | d5::_ => 9
 | d6::_ => 3
 | d7::w => 12 + lag w

theorem filled : encode [d1] = blankSide := by
  change tag [o,o,o,o] blankSide = blankSide
  simp [tag,pad]

theorem digitStart : encode [d2] = triple blankSide := by
  change tag [i,i,i,o] blankSide = triple blankSide
  simp [tag,pad,triple]

theorem tick (w : List Digit) (l : Side) :
    Goes oct (up l (encode w)) (lag w) (done l (encode (advance w))) := by
  induction w generalizing l with
  | nil =>
    have c : Goes oct (up l (encode [d1])) 9 (done l (encode [d2])) := by rfl
    rw [filled] at c
    exact c
  | cons hd w ih =>
    cases hd with
    | d0 => rfl
    | d1 => rfl
    | d2 => rfl
    | d3 => rfl
    | d4 => rfl
    | d5 => rfl
    | d6 => rfl
    | d7 =>
      let z := tag [o,i,i] (put i l)
      have p : Goes oct (up l (encode (d7::w))) 4 (up z (encode w)) := by rfl
      have q : Goes oct (done z (encode (advance w))) 8
          (done l (encode (d0::advance w))) := by rfl
      have k := (p.join (ih z)).join q
      rw [advance,lag]
      exact k.cost (by omega)

def device : Device oct Digit := ⟨encode,advance,lag,[d2],digitStart,tick⟩
theorem exactTicks (n : Nat) :
    run oct (clock device n) start = some (phase (n+2) (encode (devices device n))) :=
  schedule device n

theorem neverHalts (t : Nat) (c : Conf) (h : run oct t start = some c) : c.q ≠ Z :=
  forever device t c h
#print axioms exactTicks
#print axioms neverHalts
end Four
end DecCounter
