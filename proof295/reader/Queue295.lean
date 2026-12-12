import Std

/-! The oldest-first queue. Emissions contain only new entries. Each "zero test"
restores its old entry incremented by one, except in the gate to a halt.
The three missing strips of the arithmetic table have no transitions here. -/
namespace Bell295
set_option autoImplicit false

def fibB : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => fibB (k + 1) + fibB k + 2

structure Queue where
  n : Nat
  Q : List Nat
  x : Nat
  deriving Repr, DecidableEq

def seed : Queue := ⟨1,[4,4,12,26],4⟩

def Valid (s : Queue) :=
  1 ≤ s.n ∧ 1 ≤ s.x ∧ (s.n = 1 → 3 ≤ s.x) ∧
  4 ≤ s.Q.length ∧ ∀ v ∈ s.Q, 1 ≤ v

def Gate (s : Queue) := ∃ v Q, s = ⟨s.n,v::Q,1⟩ ∧
  3 ≤ s.n ∧ 2*fibB (s.n+2) ≤ v

-- Here Q denotes the entire input queue in up and pair, and the
-- tail of the input queue in the four rows with explicit front v.
def upV (Q : List Nat) (x : Nat) := Q.sum + x - 1
def takeV (n v : Nat) (Q : List Nat) := v + Q.sum + fibB (n+2)
def pair1 (n x : Nat) (Q : List Nat) := 3*Q.sum + fibB n + x - 3
def pair2 (n x : Nat) (Q : List Nat) := Q.sum + pair1 n x Q + x + fibB (n-1) + 2
def small1 (n v : Nat) (Q : List Nat) := 3*Q.sum + fibB n + v - 2
def small2 (n v : Nat) (Q : List Nat) := (v+1) + Q.sum + small1 n v Q + fibB (n-1) + 2
def enter1 (v : Nat) (Q : List Nat) := v + Q.sum
def exit1 (n v : Nat) (Q : List Nat) :=
  3*(Q.sum + enter1 v Q) + fibB (n+1) + (v - fibB n) - 3
def enter2 (n v : Nat) (Q : List Nat) :=
  Q.sum + enter1 v Q + (v - fibB n) - 1
def exit2 (n v : Nat) (Q : List Nat) :=
  7*(Q.sum + enter1 v Q + enter2 n v Q) + fibB n + 3*v - 6
def return2 (n v : Nat) (Q : List Nat) :=
  (v+1) + Q.sum + enter1 v Q + enter2 n v Q + exit2 n v Q + fibB (n-1) + 4

inductive Step : Queue → List Nat → Queue → Prop
 | up (n x : Nat) (Q : List Nat) (hn : 1 ≤ n) (hx : fibB n + 2 ≤ x) :
     Step ⟨n,Q,x⟩ [upV Q x] ⟨n+1,Q ++ [upV Q x],x-fibB n-1⟩
 | take (n v : Nat) (Q : List Nat) (hn : 2 ≤ n) :
     Step ⟨n,v::Q,fibB n+1⟩ [takeV n v Q] ⟨n,Q ++ [takeV n v Q],v+fibB n+3⟩
 | pair (n x : Nat) (Q : List Nat) (hn : 2 ≤ n)
     (lo : 2 ≤ x) (hi : x ≤ fibB n) :
     Step ⟨n,Q,x⟩ [pair1 n x Q,pair2 n x Q]
       ⟨n,Q ++ [pair1 n x Q,pair2 n x Q],x+2⟩
 | small (n v : Nat) (Q : List Nat) (hn : 3 ≤ n) (hv : v < fibB n) :
     Step ⟨n,v::Q,1⟩ [small1 n v Q,small2 n v Q]
       ⟨n,(v+1)::(Q ++ [small1 n v Q,small2 n v Q]),2⟩
 | mid (n v : Nat) (Q : List Nat) (hn : 3 ≤ n)
     (lo : fibB n + 2 ≤ v) (hi : v+2 ≤ fibB (n+2)) :
     Step ⟨n,v::Q,1⟩ [enter1 v Q,exit1 n v Q]
       ⟨n,(v+1)::(Q ++ [enter1 v Q,exit1 n v Q]),2⟩
 | large (n v : Nat) (Q : List Nat) (hn : 3 ≤ n)
     (lo : fibB (n+2) + 1 ≤ v) (hi : v+2 ≤ 2*fibB (n+2)) :
     Step ⟨n,v::Q,1⟩ [enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q]
       ⟨n,(v+1)::(Q ++ [enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q]),4⟩

inductive Writes : Queue → List Nat → Queue → Prop
 | done (s : Queue) : Writes s [] s
 | next {s u t : Queue} {a b : List Nat}
     (head : Step s a u) (tail : Writes u b t) : Writes s (a ++ b) t

theorem valid_seed : Valid seed := by
  simp [Valid, seed] <;> omega

end Bell295
