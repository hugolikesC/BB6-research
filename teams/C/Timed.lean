import Std
/- Timed BB(6) reductions, team C. Uses no dependencies beyond Std.
   The cut convention follows the local Antihydra file. Here we always store
   the scanned cell as r(0), even immediately after a left move. -/
namespace Late
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

inductive Q | A | B | C | D | E | F | Z deriving DecidableEq
open Q
abbrev Tape := Nat → Bool
def nil : Tape := fun _ => false
def put (b : Bool) (t : Tape) : Tape
  | 0 => b
  | n+1 => t n
def drop (t : Tape) : Tape := fun n => t (n+1)
abbrev I := put true
abbrev O := put false
def U : Nat → Tape → Tape
  | 0, t => t
  | n+1, t => I (U n t)
def P : Nat → Tape → Tape
  | 0, t => t
  | n+1, t => O (I (P n t))

theorem eta (t : Tape) : put (t 0) (drop t) = t := by funext n; cases n <;> rfl
theorem pad : O nil = nil := by funext n; cases n <;> rfl
theorem catU (m n : Nat) (t : Tape) : U m (U n t) = U (m+n) t := by
  induction m with
  | zero => simp [U]
  | succ m ih => rw [Nat.succ_add, U, U, ih]
theorem catP (m n : Nat) (t : Tape) : P m (P n t) = P (m+n) t := by
  induction m with
  | zero => simp [P]
  | succ m ih => rw [Nat.succ_add, P, P, ih]
theorem u1 (m : Nat) (t : Tape) : U m (I t) = U (m+1) t := catU m 1 t
theorem u2 (m : Nat) (t : Tape) : U m (I (I t)) = U (m+2) t := catU m 2 t
theorem p1 (m : Nat) (t : Tape) : P m (O (I t)) = P (m+1) t := catP m 1 t

structure Cfg where
  q : Q
  l : Tape
  r : Tape

abbrev R := Cfg.mk
def L (q : Q) (l r : Tape) : Cfg := R q (drop l) (put (l 0) r)
def blank := R A nil nil
inductive Act | left (s : Bool) (q : Q) | right (s : Bool) (q : Q)
open Act
abbrev Program := Q → Bool → Act
def step (p : Program) (c : Cfg) : Cfg :=
  if c.q = Z then c else
    match p c.q (c.r 0) with
    | left s q => L q c.l (put s (drop c.r))
    | right s q => R q (put s c.l) (drop c.r)
def run (p : Program) : Nat → Cfg → Cfg
  | 0, c => c
  | n+1, c => run p n (step p c)
theorem join (p : Program) (i j : Nat) (c : Cfg) :
    run p (i+j) c = run p j (run p i c) := by
  induction i generalizing c with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add, run, ih]; rfl

structure Goes (p : Program) (i : Nat) (a b : Cfg) : Prop where
  eq : run p i a = b
theorem Goes.more {p : Program} {i j : Nat} {a b c : Cfg}
    (h : Goes p i a b) (k : Goes p j b c) : Goes p (i+j) a c := by
  constructor
  rw [join, h.eq, k.eq]
theorem Goes.time {p : Program} {i j : Nat} {a b : Cfg}
    (h : Goes p i a b) (he : i = j) : Goes p j a b := he ▸ h

theorem frozen (p : Program) (n : Nat) {c : Cfg} (h : c.q = Z) :
    run p n c = c := by
  have e : step p c = c := by simp [step, h]
  induction n with
  | zero => rfl
  | succ n ih => rw [run,e,ih]
theorem Goes.safe {p : Program} {i : Nat} {a b : Cfg}
    (h : Goes p i a b) (hb : b.q ≠ Z) (t : Nat) (ht : t ≤ i) :
    (run p t a).q ≠ Z := by
  intro hz
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  have e := h.eq
  rw [hd, join, frozen p d hz] at e
  exact hb (e ▸ hz)

def First (p : Program) (a : Cfg) (t : Nat) (z : Cfg) : Prop :=
  Goes p t a z ∧ z.q = Z ∧ ∀ i, i < t → (run p i a).q ≠ Z
theorem Goes.last {p : Program} {n : Nat} {a b z : Cfg}
    (h : Goes p n a b) (hb : b.q ≠ Z) (s : step p b = z) (hz : z.q = Z) :
    First p a (n+1) z :=
  ⟨h.more (show Goes p 1 b z from ⟨s⟩), hz, fun i hi => h.safe hb i (by omega)⟩

namespace M32
-- 1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---. Use 1RZ to complete F1.
def tm : Program
  | A,false => right true B
  | A,true  => left false E
  | B,false => left true C
  | B,true  => right true A
  | C,false => right true A
  | C,true  => left true D
  | D,false => left false C
  | D,true  => left false A
  | E,false => right false E
  | E,true  => right true F
  | F,false => right false C
  | F,true  => right true Z
  | Z,s     => right s Z
abbrev T := Goes tm
def X (m k b : Nat) := R C (P k (U m nil)) (U b nil)
theorem start : T 2 blank (X 0 0 2) := by constructor; rfl

theorem leftC (k : Nat) (l r : Tape) :
    T (2*k) (R C (P k l) (I r)) (R C l (I (P k r))) := by
  induction k generalizing r with
  | zero => constructor; rfl
  | succ k ih =>
    have h : T 2 (R C (P (k+1) l) (I r)) (R C (P k l) (I (O (I r)))) := by constructor; rfl
    have g := h.more (ih (O (I r)))
    rw [p1] at g
    exact g.time (by omega)

theorem rightC (k : Nat) (l r : Tape) :
    T (4*k) (R C l (P k r)) (R C (P k l) r) := by
  induction k generalizing l with
  | zero => constructor; rfl
  | succ k ih =>
    have h : T 4 (R C l (P (k+1) r)) (R C (O (I l)) (P k r)) := by constructor; rfl
    have g := h.more (ih (O (I l)))
    rw [p1] at g
    exact g.time (by omega)

theorem rightA (k : Nat) (l r : Tape) :
    T (2*k) (R A l (P k r)) (R A (U (2*k) l) r) := by
  induction k generalizing l with
  | zero => constructor; rfl
  | succ k ih =>
    have h : T 2 (R A l (P (k+1) r)) (R A (I (I l)) (P k r)) := by constructor; rfl
    have g := h.more (ih (I (I l)))
    rw [u2, ← Nat.mul_succ] at g
    exact g.time (by omega)

theorem backC (k : Nat) (l r : Tape) :
    T (4*k) (R C (I (P k l)) (I r)) (R C (I l) (I (U (2*k) r))) := by
  induction k generalizing r with
  | zero => constructor; rfl
  | succ k ih =>
    have h : T 4 (R C (I (P (k+1) l)) (I r))
        (R C (I (P k l)) (I (I (I r)))) := by constructor; rfl
    have g := h.more (ih (I (I r)))
    rw [u2, ← Nat.mul_succ] at g
    exact g.time (by omega)

theorem empty (m k : Nat) : T (4*k+3) (X m k 0) (X (m+1) 0 (2*k+2)) := by
  have h : T 3 (X m k 0) (R C (I (P k (U m nil))) (I (I nil))) := by constructor; rfl
  have g := h.more (backC k (U m nil) (I nil))
  rw [u1] at g
  exact g.time (by omega)

theorem mainStep (m k b : Nat) :
    T (6*k+9) (X (m+3) k (b+1)) (X m (k+2) b) := by
  have h : T 5 (R C (U (m+3) nil) (I (P k (U b nil))))
      (R C (O (I (U m nil))) (P (k+1) (U b nil))) := by constructor; rfl
  have g := ((leftC k (U (m+3) nil) (U b nil)).more h).more
    (rightC (k+1) (O (I (U m nil))) (U b nil))
  rw [p1] at g
  exact g.time (by omega)

theorem turnD (k : Nat) (r : Tape) :
    T (2*k+4) (R D nil (P (k+1) r)) (R A (U (2*k+3) nil) r) := by
  have h : T 2 (R D nil (P (k+1) r)) (R A (I nil) (P (k+1) r)) := by constructor; rfl
  have g := h.more (rightA (k+1) (I nil) r)
  rw [u1, show 2*(k+1)+1 = 2*k+3 by omega] at g
  exact g.time (by omega)

theorem turn0 (k : Nat) (r : Tape) :
    T (2*k+1) (R C (P k nil) (I r)) (R D nil (P (k+1) r)) := by
  have h : T 1 (R C nil (I (P k r))) (R D nil (P (k+1) r)) := by constructor; rfl
  exact (leftC k nil r).more h

theorem expose (r : Tape) :
    T 7 (R C (U 2 nil) (I r)) (R F (I nil) r) := by
  have h : T 3 (R C (U 2 nil) (I r)) (R E nil (O (O (O (I r))))) := by constructor; rfl
  have j : T 4 (R E nil (O (O (O (I r))))) (R F (I (O (O (O nil)))) r) := by constructor; rfl
  rw [pad,pad,pad] at j
  exact h.more j

theorem shortBack (r : Tape) :
    T 10 (R C (P 1 (U 2 nil)) (I r)) (R C (P 1 nil) (I r)) := by
  have h := (leftC 1 (U 2 nil) r).more (expose (P 1 r))
  have j : T 1 (R F (I nil) (P 1 r)) (R C (P 1 nil) (I r)) := by constructor; rfl
  exact h.more j

theorem turn1 (k : Nat) (r : Tape) :
    T (2*(k+1)+25) (R C (P (k+1) (I nil)) (I r)) (R D nil (P (k+3) r)) := by
  have e : T 4 (R C (I nil) (I (P (k+1) r))) (R C nil (U 3 (P (k+1) r))) := by constructor; rfl
  have f1 : T 4 (R C nil (U 3 (P (k+1) r)))
      (R B (U 2 nil) (U 3 (P (k+1) r))) := by constructor; rfl
  have f2 : T 4 (R B (U 2 nil) (U 3 (P (k+1) r)))
      (R C (P 1 (U 2 nil)) (I (P (k+1) r))) := by constructor; rfl
  have f := f1.more f2
  have g := shortBack (P (k+1) r)
  have j : T 3 (R C (P 1 nil) (I (P (k+1) r))) (R D nil (P (k+3) r)) := by constructor; rfl
  have h := ((e.more f).more g).more j
  exact (leftC (k+1) (I nil) r).more h

theorem turn2 (k : Nat) (r : Tape) :
    T (2*(k+2)+11) (R C (P (k+2) (I (I nil))) (I r)) (R D nil (P (k+3) r)) := by
  have j : T 4 (R F (I nil) (P (k+2) r)) (R D nil (P (k+3) r)) := by constructor; rfl
  have h := (expose (P (k+2) r)).more j
  exact (leftC (k+2) (I (I nil)) r).more h

theorem fin1 (k : Nat) :
    T (2*k+6) (R D nil (P (k+1) nil)) (X (2*k+3) 0 2) := by
  have h : T 2 (R A (U (2*k+3) nil) nil) (X (2*k+3) 0 2) := by constructor; rfl
  exact ((turnD k nil).more h).time (by omega)

theorem fin2 (k b : Nat) :
    T (2*k+7) (R D nil (P (k+1) (U (b+1) nil))) (X (2*k+2) 1 b) := by
  have h : T 3 (R A (U (2*k+3) nil) (U (b+1) nil)) (X (2*k+2) 1 b) := by constructor; rfl
  exact ((turnD k (U (b+1) nil)).more h).time (by omega)

theorem zero1 (k : Nat) : T (4*k+7) (X 0 k 1) (X (2*k+3) 0 2) :=
  ((turn0 k nil).more (fin1 k)).time (by omega)
theorem zero2 (k b : Nat) : T (4*k+8) (X 0 k (b+2)) (X (2*k+2) 1 b) :=
  ((turn0 k (U (b+1) nil)).more (fin2 k b)).time (by omega)
theorem one0 (b : Nat) : T 4 (X 1 0 (b+1)) (X 0 0 (b+3)) := by constructor; rfl
theorem one1 (k : Nat) : T (4*(k+1)+33) (X 1 (k+1) 1) (X (2*k+7) 0 2) := by
  have g := (turn1 k nil).more (fin1 (k+2))
  rw [show 2*(k+2)+3 = 2*k+7 by omega] at g
  exact g.time (by omega)
theorem one2 (k b : Nat) :
    T (4*(k+1)+34) (X 1 (k+1) (b+2)) (X (2*k+6) 1 b) := by
  have g := (turn1 k (U (b+1) nil)).more (fin2 (k+2) b)
  rw [show 2*(k+2)+2 = 2*k+6 by omega] at g
  exact g.time (by omega)
theorem two01 : T 8 (X 2 0 1) (X 0 1 0) :=
  (expose nil).more (show T 1 (R F (I nil) nil) (X 0 1 0) by constructor; rfl)
theorem gate (b : Nat) :
    First tm (X 2 0 (b+2)) 8 (R Z (I (I nil)) (U b nil)) := by
  have h : T 7 (X 2 0 (b+2)) (R F (I nil) (U (b+1) nil)) := expose (U (b+1) nil)
  exact h.last (by intro hF; cases hF) rfl rfl
theorem two10 (b : Nat) : T 10 (X 2 1 (b+1)) (X 0 1 (b+1)) := shortBack (U b nil)
theorem two1 (k : Nat) : T (4*(k+2)+17) (X 2 (k+2) 1) (X (2*k+7) 0 2) := by
  have g := (turn2 k nil).more (fin1 (k+2))
  rw [show 2*(k+2)+3 = 2*k+7 by omega] at g
  exact g.time (by omega)
theorem two2 (k b : Nat) :
    T (4*(k+2)+18) (X 2 (k+2) (b+2)) (X (2*k+6) 1 b) := by
  have g := (turn2 k (U (b+1) nil)).more (fin2 (k+2) b)
  rw [show 2*(k+2)+2 = 2*k+6 by omega] at g
  exact g.time (by omega)

def sweepCost (k t : Nat) := 6*t*(k+t)+3*t
theorem sweep (m k b t : Nat) :
    T (sweepCost k t) (X (m+3*t) k (b+t)) (X m (k+2*t) b) := by
  induction t generalizing k with
  | zero => simp [sweepCost]; constructor; rfl
  | succ t ih =>
    have g := (mainStep (m+3*t) k (b+t)).more (ih (k+2))
    rw [show k+2+2*t = k+2*(t+1) by omega] at g
    rw [show m+3*(t+1) = m+3*t+3 by omega]
    apply g.time
    simp only [sweepCost, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

end M32

namespace M447
-- 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE. Complete D0 with 1RZ.
def tm : Program
  | A,false => right true B
  | A,true  => right true F
  | B,false => left false C
  | B,true  => right false F
  | C,false => right true D
  | C,true  => left true C
  | D,false => right true Z
  | D,true  => left false E
  | E,false => right false C
  | E,true  => left true F
  | F,false => right true A
  | F,true  => left false E
  | Z,s     => right s Z
abbrev T := Goes tm
def X (a b : Nat) := R A (U a nil) (I (U b nil))
def Y (x y z : Nat) := R C (O (U x nil)) (P (y+1) (O (U z nil)))
def V (k d : Nat) := R A (U (4*k+1) nil) (I (O (O (U d nil))))
theorem start : T 7 blank (X 1 0) := by
  have e : T 4 blank (R D (I nil) (I (O nil))) := by constructor; rfl
  have f : T 3 (R D (I nil) (I (O nil))) (R A (I nil) (I (O (O nil)))) := by constructor; rfl
  have h := e.more f
  rw [pad, pad] at h
  exact h

theorem backC (n : Nat) (l r : Tape) :
    T n (L C (U n l) r) (L C l (U n r)) := by
  induction n generalizing r with
  | zero => constructor; rfl
  | succ n ih =>
    have h : T 1 (L C (U (n+1) l) r) (L C (U n l) (I r)) := by constructor; rfl
    have g := h.more (ih (I r))
    rw [u1] at g
    exact g.time (by omega)

theorem backE (n : Nat) (l r : Tape) :
    T (2*n) (L E (U (2*n) l) r) (L E l (P n r)) := by
  induction n generalizing r with
  | zero => constructor; rfl
  | succ n ih =>
    have h : T 2 (L E (U (2*n+2) l) r) (L E (U (2*n) l) (O (I r))) := by constructor; rfl
    have g := h.more (ih (O (I r)))
    rw [p1, ← Nat.mul_succ] at g
    exact g.time (by omega)

theorem rightF (n : Nat) (l r : Tape) :
    T (2*n) (R F l (P n r)) (R F (U (2*n) l) r) := by
  induction n generalizing l with
  | zero => constructor; rfl
  | succ n ih =>
    have h : T 2 (R F l (P (n+1) r)) (R F (I (I l)) (P n r)) := by constructor; rfl
    have g := h.more (ih (I (I l)))
    rw [u2, ← Nat.mul_succ] at g
    exact g.time (by omega)

theorem retE (m b : Nat) :
    T (4*m+4) (L E (U (2*m+1) nil) (O (U (b+1) nil))) (X (2*m+3) b) := by
  have s := backE m (I nil) (O (U (b+1) nil))
  rw [u1] at s
  have t : T 3 (L E (I nil) (P m (O (U (b+1) nil))))
      (R F (I (I nil)) (P m (O (U (b+1) nil)))) := by constructor; rfl
  have g := (s.more t).more (rightF m (I (I nil)) (O (U (b+1) nil)))
  rw [u2] at g
  have j : T 1 (R F (U (2*m+2) nil) (O (U (b+1) nil))) (X (2*m+3) b) := by constructor; rfl
  exact (g.more j).time (by omega)

theorem retC (m b : Nat) :
    T (b+4*m+8) (L C (U (b+2) (O (U (2*m) nil))) nil) (X (2*m+3) b) := by
  have h : T 2 (L C (O (U (2*m) nil)) (U (b+2) nil))
      (L E (U (2*m+1) nil) (O (U (b+1) nil))) := by constructor; rfl
  exact (((backC (b+2) (O (U (2*m) nil)) nil).more h).more (retE m b)).time (by omega)

theorem b0 (a : Nat) : T (a+13) (X a 0) (X 3 (a+1)) := by
  have h : T 4 (X a 0) (L C (U (a+3) nil) (O nil)) := by constructor; rfl
  rw [pad] at h
  have g := retC 0 (a+1)
  change T _ (L C (U (a+3) (O nil)) nil) _ at g
  rw [pad] at g
  exact (h.more g).time (by omega)

theorem entry (k z : Nat) : T (2*k+5) (X (2*k+1) (z+1)) (Y 0 k z) := by
  have h : T 2 (X (2*k+1) (z+1)) (L E (U (2*k+2) nil) (O (U z nil))) := by constructor; rfl
  rw [← Nat.mul_succ] at h
  have g := h.more (backE (k+1) nil (O (U z nil)))
  have j : T 1 (L E nil (P (k+1) (O (U z nil)))) (Y 0 k z) := by constructor; rfl
  exact (g.more j).time (by omega)

def Half (x y z : Nat) := R A (U (2*y+1) (O (U (x+4) nil))) (U z nil)
theorem half (x y z : Nat) :
    T (2*y+9) (Y x (y+1) z) (Half x y z) := by
  have e : T 4 (Y x (y+1) z)
      (R A (U (x+1) nil) (I (O (P (y+1) (O (U z nil)))))) := by constructor; rfl
  have f : T 4 (R A (U (x+1) nil) (I (O (P (y+1) (O (U z nil))))))
      (R F (O (U (x+4) nil)) (P y (O (U z nil)))) := by constructor; rfl
  have h := e.more f
  have g := h.more (rightF y (O (U (x+4) nil)) (O (U z nil)))
  have j : T 1 (R F (U (2*y) (O (U (x+4) nil))) (O (U z nil))) (Half x y z) := by constructor; rfl
  exact (g.more j).time (by omega)

theorem cycle (x y z : Nat) :
    T (4*y+14) (Y x (y+1) (z+2)) (Y (x+4) y z) := by
  have h : T 2 (Half x y (z+2))
      (L E (U (2*y+2) (O (U (x+4) nil))) (O (U z nil))) := by constructor; rfl
  rw [← Nat.mul_succ] at h
  have g := ((half x y (z+2)).more h).more (backE (y+1) (O (U (x+4) nil)) (O (U z nil)))
  have j : T 1 (L E (O (U (x+4) nil)) (P (y+1) (O (U z nil)))) (Y (x+4) y z) := by constructor; rfl
  exact (g.more j).time (by omega)

def repeatCost (y t : Nat) := 4*y*t + 2*t*t + 12*t
theorem repeatY (x y z t : Nat) :
    T (repeatCost y t) (Y x (y+t) (z+2*t)) (Y (x+4*t) y z) := by
  induction t generalizing x with
  | zero => simp [repeatCost]; constructor; rfl
  | succ t ih =>
    have g := (cycle x (y+t) (z+2*t)).more (ih (x+4))
    rw [show x+4+4*t = x+4*(t+1) by omega] at g
    rw [show z+2*(t+1) = z+2*t+2 by omega]
    apply g.time
    simp only [repeatCost, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

def pre (y t : Nat) := 2*(y+t)+5 + repeatCost y t
theorem advance (y z t : Nat) :
    T (pre y t) (X (2*(y+t)+1) (z+2*t+1)) (Y (4*t) y z) := by
  have g := (entry (y+t) (z+2*t)).more (repeatY 0 y z t)
  rw [Nat.zero_add] at g
  exact g

def low (y t e : Nat) := pre (y+1) t + (2*y+9) + (2+2*e) + (2*y+2*e+4*(2*t+2)+8)
theorem low1 (y t : Nat) :
    T (low y t 0) (X (2*(y+1+t)+1) (2*t+1)) (X (4*t+7) (2*y)) := by
  have g := (advance (y+1) 0 t).more (half (4*t) y 0)
  rw [Nat.zero_add] at g
  have h : T 2 (Half (4*t) y 0) (L C (U (2*y+2) (O (U (4*t+4) nil))) (O nil)) := by constructor; rfl
  rw [pad] at h
  have j := retC (2*t+2) (2*y)
  rw [show 2*(2*t+2) = 4*t+4 by omega] at j
  exact (g.more h).more j
theorem low2 (y t : Nat) :
    T (low y t 1) (X (2*(y+1+t)+1) (2*t+2)) (X (4*t+7) (2*y+2)) := by
  have g := (advance (y+1) 1 t).more (half (4*t) y 1)
  rw [show 1+2*t+1 = 2*t+2 by omega] at g
  have h : T 4 (Half (4*t) y 1) (L C (U (2*y+4) (O (U (4*t+4) nil))) (O nil)) := by constructor; rfl
  rw [pad] at h
  have j := retC (2*t+2) (2*y+2)
  rw [show 2*(2*t+2) = 4*t+4 by omega] at j
  exact (g.more h).more j

def base (k : Nat) := pre 0 k + 4
theorem high (k d : Nat) :
    T (base k) (X (2*k+1) (2*k+1+d)) (V k d) := by
  have g := advance 0 d k
  rw [Nat.zero_add, show d+2*k+1 = 2*k+1+d by omega] at g
  have h : T 4 (Y (4*k) 0 d) (V k d) := by constructor; rfl
  exact g.more h
theorem equal (k : Nat) : T (base k) (X (2*k+1) (2*k+1)) (X (4*k+1) 0) := by
  have g := high k 0
  change T _ _ (R A (U (4*k+1) nil) (I (O (O nil)))) at g
  rw [pad,pad] at g
  exact g
theorem postF (k d : Nat) :
    T 4 (V k (d+1)) (R F (O (U (4*k+4) nil)) (U d nil)) := by constructor; rfl
theorem postD (k d : Nat) :
    T 7 (V k (d+2)) (R D (I (O (U (4*k+4) nil))) (U d nil)) := by
  have h : T 3 (R F (O (U (4*k+4) nil)) (U (d+1) nil))
      (R D (I (O (U (4*k+4) nil))) (U d nil)) := by constructor; rfl
  exact (postF k (d+1)).more h
theorem plus1 (k : Nat) :
    T (base k + 7 + (4*(2*k+2)+8)) (X (2*k+1) (2*k+2)) (X (4*k+7) 0) := by
  have f : T 3 (R F (O (U (4*k+4) nil)) nil)
      (L C (U 2 (O (U (4*k+4) nil))) (O nil)) := by constructor; rfl
  have h := (postF k 0).more f
  rw [pad] at h
  have j := retC (2*k+2) 0
  rw [show 2*(2*k+2) = 4*k+4 by omega, Nat.zero_add] at j
  exact ((high k 1).more h).more j

def final (k : Nat) := R Z (I (I (O (U (4*k+4) nil)))) nil
theorem gate (k : Nat) :
    First tm (X (2*k+1) (2*k+3)) (base k + 8) (final k) := by
  have h := postD k 0
  exact ((high k 2).more h).last (by intro hD; cases hD) rfl rfl
theorem plus3 (k : Nat) :
    T (base k + 10) (X (2*k+1) (2*k+4)) (X (4*k+5) 0) := by
  have f : T 3 (R D (I (O (U (4*k+4) nil))) (U 1 nil))
      (R A (U (4*k+5) nil) (I (O nil))) := by constructor; rfl
  rw [pad] at f
  have h := (postD k 1).more f
  exact (high k 3).more h
theorem plus4 (k b : Nat) :
    T (base k + 12) (X (2*k+1) (2*k+5+b)) (X (4*k+7) b) := by
  have f : T 5 (R D (I (O (U (4*k+4) nil))) (U (b+2) nil)) (X (4*k+7) b) := by constructor; rfl
  have h := (postD k (b+2)).more f
  have g := (high k (b+4)).more h
  rw [show 2*k+1+(b+4) = 2*k+5+b by omega] at g
  exact g

end M447
end Late
