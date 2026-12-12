import Std
/-!
Two exact return maps for the fourth mutation shell. The two nonhalting
statuses were already in BusyCoq Indv1.nonhalt190 and Indv3.nonhalt591.
-/
namespace PairReturns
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


inductive Mode where | leftGap | rightGap
open Mode
-- leftGap  1RB1RA_1RC1LB_1LD0RF_1RA0LE_1RZ1LD_1RA1RF
-- rightGap 1RB1RA_1RC1RZ_1LD0RE_1LF1LC_0LD1RC_1RA0LE
def rule (m : Mode) : State → Bool → Option (Bool × Dir × State)
 | A,o => some (i,R,B)
 | A,i => some (i,R,A)
 | B,o => some (i,R,C)
 | B,i => some (match m with | leftGap => (i,L,B) | rightGap => (i,R,Z))
 | C,o => some (i,L,D)
 | C,i => some (match m with | leftGap => (o,R,F) | rightGap => (o,R,E))
 | D,o => some (match m with | leftGap => (i,R,A) | rightGap => (i,L,F))
 | D,i => some (match m with | leftGap => (o,L,E) | rightGap => (i,L,C))
 | E,o => some (match m with | leftGap => (i,R,Z) | rightGap => (o,L,D))
 | E,i => some (match m with | leftGap => (i,L,D) | rightGap => (i,R,C))
 | F,o => some (i,R,A)
 | F,i => some (match m with | leftGap => (i,R,F) | rightGap => (o,L,E))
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
local notation "z" => blankSide
theorem pad : put o blankSide = blankSide := by funext n; cases n <;> rfl

def rep (f : Side → Side) : Nat → Side → Side
 | 0,r => r
 | n+1,r => f (rep f n r)
abbrev u := rep (put i)
abbrev v := rep (tag [i,o])
abbrev w := rep (tag [o,i])

theorem repEnd (f : Side → Side) (n : Nat) (r : Side) :
    rep f n (f r) = rep f (n+1) r := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem repAdd (f : Side → Side) (n k : Nat) (r : Side) :
    rep f n (rep f k r) = rep f (k+n) r := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem exchange (m : Mode) (g : Side → Side → Conf) (f h : Side → Side)
    (k : Nat) (one : ∀ l r, Goes m (g l (f r)) k (g (h l) r))
    (l r : Side) (n : Nat) : Goes m (g l (rep f n r)) (k*n) (g (rep h n l) r) := by
  induction n generalizing l with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    have a := (one l (rep f n r)).join (ih (h l))
    rw [repEnd] at a
    exact a.cost (by rw [Nat.mul_succ, Nat.add_comm])

theorem pairLift (n : Nat) (s : Side) :
    rep (tag [i,i]) n s = u (2*n) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih, Nat.mul_succ]
    rfl

theorem front (n : Nat) (s : Side) :
    v n (put i s) = put i (w n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tag [i,o] (v n (put i s)) = _
    rw [ih]; rfl

theorem forever {α : Type} (m : Mode) (h : α → Conf) (f : α → α) (t : α → Nat)
    (p : ∀ x, 0 < t x) (r : ∀ x, Goes m (h x) (t x) (h (f x)))
    (a : α) (n : Nat) (init : Goes m start n (h a)) :
    ∀ j c, run m j start = some c → c.q ≠ Z := by
  have long : ∀ k, ∃ b u, k ≤ u ∧ Goes m start u (h b) := by
    intro k
    induction k with
    | zero => exact ⟨a,n,Nat.zero_le _,init⟩
    | succ k ih =>
      obtain ⟨b,u,ku,g⟩ := ih
      have := p b
      exact ⟨f b,u+t b,by omega,g.join (r b)⟩
  intro j c e
  obtain ⟨b,u,ku,g⟩ := long (j+1)
  exact g.alive ku e

def drive (l r : Side) : Conf := ⟨l,R,A,r⟩
def back (l r : Side) : Conf := ⟨l,L,D,r⟩
def out (l r : Side) : Conf := ⟨l,R,F,r⟩
def rev (l r : Side) : Conf := ⟨l,L,B,r⟩
def cross (l r : Side) : Conf := ⟨l,R,C,r⟩
def endR (l r : Side) : Conf := ⟨l,R,E,r⟩

namespace LeftGap
local notation "M" => leftGap
theorem sweepF (l r : Side) (n : Nat) :
    Goes M (out l (u n r)) n (out (u n l) r) :=
  (exchange M out (put i) (put i) 1 (by intros; rfl) l r n).cost (by omega)

theorem sweepB (l r : Side) (n : Nat) :
    Goes M (rev (u n l) r) n (rev l (u n r)) :=
  (exchange M (fun a b => rev b a) (put i) (put i) 1 (by intros; rfl) r l n).cost (by omega)

theorem pairs (l r : Side) (n : Nat) :
    Goes M (back (u (2*n) l) r) (2*n) (back l (v n r)) := by
  have h := exchange M (fun a b => back b a) (tag [i,i]) (tag [i,o]) 2 (by intros; rfl) r l n
  rw [pairLift] at h
  exact h

def stage (n : Nat) := out (u (4*n+3) (put o (u (n+1) z))) z
def pass (x y k : Nat) := out (put o (u x z)) (u y (w (2*k) z))

theorem prepare (n : Nat) : Goes M (stage n) (5*n+20) (pass 1 (n+4) (n+1)) := by
  have a : Goes M (stage n) 4 (back (u (2*(2*n+3)) (put o (u (n+1) z))) (put i z)) := by
    rw [show 2*(2*n+3) = 4*n+3+3 by omega];rfl
  have k := a.join (pairs _ _ _)
  have b : Goes M (back (put o (u (n+1) z)) (v (2*n+3) (put i z))) 4
      (rev (u (n+4) z) (v (2*n+2) (put i z))) := by rfl
  have k := (k.join b).join (sweepB z _ (n+4))
  rw [front,show 2*n+2=2*(n+1) by omega] at k
  change Goes _ _ _ (rev z (u (n+4) (put i (w (2*(n+1)) z)))) at k
  unfold u at k
  rw [repEnd] at k
  have c : Goes M (rev z (u (n+4+1) (w (2*(n+1)) z))) 2
      (pass 1 (n+4) (n+1)) := by rfl
  exact (k.join c).cost (by omega)

theorem push (x y k : Nat) :
    Goes M (pass x y (k+1)) (2*y+9) (pass (x+1) (y+3) k) := by
  have a := sweepF (put o (u x z)) (w (2*(k+1)) z) y
  have b : Goes M (out (u y (put o (u x z))) (w (2*(k+1)) z)) 4
      (rev (u (y+3) (put o (u x z))) (put i (w (2*k) z))) := by
    rw [Nat.mul_succ];rfl
  have t := (a.join b).join (sweepB _ _ (y+3))
  unfold u at t
  rw [repEnd] at t
  have c : Goes M (rev (put o (u x z)) (u (y+3+1) (w (2*k) z))) 2
      (pass (x+1) (y+3) k) := by rfl
  exact (t.join c).cost (by omega)

def process : Nat → Nat → Nat
 | 0,y => y
 | k+1,y => 2*y+9+process k (y+3)

theorem finish (x y k : Nat) :
    Goes M (pass x y k) (process k y) (out (u (y+3*k) (put o (u (x+k) z))) z) := by
  induction k generalizing x y with
  | zero => exact sweepF _ z y
  | succ k ih =>
    have d := (push x y k).join (ih (x+1) (y+3))
    rw [show y+3*(k+1)=y+3+3*k by omega,show x+(k+1)=x+1+k by omega]
    exact d

def elapsed (n : Nat) := 5*n+20+process (n+1) (n+4)
theorem next (n : Nat) : Goes M (stage n) (elapsed n) (stage (n+1)) := by
  have d := (prepare n).join (finish _ _ _)
  rw [show n+4+3*(n+1)=4*(n+1)+3 by omega,show 1+(n+1)=n+1+1 by omega] at d
  exact d
theorem never : ∀ j c, run M j start = some c → c.q ≠ Z :=
  forever M stage Nat.succ elapsed (by intro n;unfold elapsed;omega) next 2 141 (by rfl)
#print axioms never
end LeftGap
namespace RightGap
local notation "M" => rightGap

theorem ones (l r : Side) (n : Nat) :
    Goes M (drive l (u n r)) n (drive (u n l) r) :=
  (exchange M drive (put i) (put i) 1 (by intros;rfl) l r n).cost (by omega)
theorem pairs (l r : Side) (n : Nat) :
    Goes M (back (v n l) r) (2*n) (back l (u (2*n) r)) := by
  have h := exchange M (fun a b => back b a) (tag [i,o]) (tag [i,i]) 2 (by intros;rfl) r l n
  rw [pairLift] at h
  exact h
theorem sweep (l r : Side) (n : Nat) :
    Goes M (cross l (u (2*n) r)) (2*n) (cross (v n l) r) := by
  have h := exchange M cross (tag [i,i]) (tag [i,o]) 2 (by intros;rfl) l r n
  rw [pairLift] at h
  exact h

def cell (x k : Nat) (s : Side) := back (u x z) (u k s)
def state (x b j : Nat) := cell x (2*b) (put o (w j z))
def border (p q : Nat) := endR (put o (v (2*q+1) (u (4*p+1) z))) z

theorem getC (x n : Nat) (r : Side) :
    Goes M (cell (x+2) (2*n) r) (2*n+3)
      (cross (v (n+1) (u x z)) r) := by
  have a : Goes M (cell (x+2) (2*n) r) 3
      (cross (tag [i,o] (u x z)) (u (2*n) r)) := by rfl
  have k := a.join (sweep _ _ _)
  unfold v at k
  rw [repEnd] at k
  exact k.cost (by omega)

theorem passEven (x n : Nat) (r : Side) :
    Goes M (cell (x+2) (2*n) (put o r)) (4*n+6) (cell x (2*n+3) r) := by
  have t := getC x n (put o r)
  have s : Goes M (cross (v (n+1) (u x z)) (put o r)) 1
      (back (v (n+1) (u x z)) (put i r)) := by rfl
  have k := (t.join s).join (pairs _ _ _)
  unfold u at k
  rw [repEnd,show 2*(n+1)+1=2*n+3 by omega] at k
  exact k.cost (by omega)

theorem passOdd (x n : Nat) (r : Side) :
    Goes M (cell (x+2) (2*n+1) r) (2*n+4)
      (endR (put o (v (n+1) (u x z))) r) := by
  have t := getC x n (put i r)
  unfold cell u at t
  rw [repEnd] at t
  have k : Goes M (cross (v (n+1) (u x z)) (put i r)) 1
      (endR (put o (v (n+1) (u x z))) r) := by rfl
  exact t.join k

theorem reopen (l : Side) (j : Nat) :
    Goes M (endR (put o (tag [i,o] l)) (w j z)) 4
      (back l (put o (w (j+1) z))) := by
  have t (r : Side) : Goes M (endR (put o (tag [i,o] l)) (put o r)) 4
      (back l (put o (tag [o,i] (put o r)))) := by rfl
  cases j with
  | zero =>
    have h := t z
    rw [pad] at h
    exact h
  | succ j => exact t (put i (w j z))

theorem inner (x b j : Nat) :
    Goes M (state (x+4) b j) (8*b+18) (state x (b+1) (j+1)) := by
  have h := passEven (x+2) b (w j z)
  rw [show 2*b+3=2*(b+1)+1 by omega] at h
  have h := h.join (passOdd x (b+1) (w j z))
  have h := h.join (reopen (v (b+1) (u x z)) j)
  exact (h.join (pairs _ _ (b+1))).cost (by omega)

def inside : Nat → Nat → Nat
  | 0,_ => 0
  | p+1,b => 8*b+18+inside p (b+1)

theorem iterate (p b j : Nat) :
    Goes M (state (4*p+1) b j) (inside p b) (state 1 (b+p) (j+p)) := by
  induction p generalizing b j with
  | zero => rfl
  | succ p ih =>
    have h := (inner (4*p+1) b j).join (ih (b+1) (j+1))
    rw [show 4*(p+1)+1=4*p+1+4 by omega,show b+(p+1)=b+1+p by omega,
        show j+(p+1)=j+1+p by omega]
    exact h

theorem prepare (p q : Nat) :
    Goes M (border p q) (4+2*(2*q)) (state (4*p+1) (2*q) 1) := by
  have h := reopen (v (2*q) (u (4*p+1) z)) 0
  exact h.join (pairs _ _ (2*q))

theorem turn (g j : Nat) :
    Goes M (state 1 g (j+1)) (2*g+15) (cell (2*g+5) 2 (w j z)) := by
  have a : Goes M (state 1 g (j+1)) 4
      (drive (put i z) (u (2*g+3) (put o (w (j+1) z)))) := by rfl
  have t := a.join (ones _ _ _)
  unfold u at t
  rw [repEnd] at t
  have b (r : Side) : Goes M
      (drive (u (2*g+4) z) (tag [o,o,i,o] r)) 8
      (cell (2*g+5) 2 (put o r)) := by rfl
  have c : Goes M (drive (u (2*g+4) z) (put o (w (j+1) z))) 8
      (cell (2*g+5) 2 (w j z)) := by
    cases j with
    | zero =>
      have h := b z
      change Goes M _ _ (cell _ _ (put o z)) at h
      rw [pad] at h
      exact h
    | succ j => exact b (put i (w j z))
  exact (t.join c).cost (by omega)

def returning : Nat → Nat → Nat
 | 0,_ => 0
 | j+1,k => 4*k+6+returning j (k+2)

theorem eat (j k x : Nat) :
    Goes M (cell (x+2*j) (2*k) (w j z)) (returning j k) (cell x (2*(k+2*j)) z) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    have t := passEven (x+2*j) k (put i (w j z))
    unfold cell u at t
    rw [repEnd, show 2*k+3+1=2*(k+2) by omega] at t
    have v1 := t.join (ih (k+2))
    rw [show x+2*(j+1)=x+2*j+2 by omega,show k+2*(j+1)=k+2+2*j by omega]
    exact v1

def finishCost (p q : Nat) :=
  2*(2*q+p)+15+returning p 1+(4*(1+2*p)+6)+(2*(2*p+2)+4)

theorem exitCorner (p q : Nat) :
    Goes M (state 1 (2*q+p) (p+1)) (finishCost p q) (border q (p+1)) := by
  have t := turn (2*q+p) p
  rw [show 2*(2*q+p)+5=4*q+5+2*p by omega] at t
  have t := t.join (eat p 1 (4*q+5))
  have e := passEven (4*q+3) (1+2*p) z
  rw [pad,show 2*(1+2*p)+3=2*(2*p+2)+1 by omega] at e
  have h := (t.join e).join (passOdd (4*q+1) (2*p+2) z)
  unfold border
  rw [show 2*(p+1)+1=2*p+2+1 by omega]
  exact h

def elapsed (p q : Nat) := 4+2*(2*q)+inside p (2*q)+finishCost p q
theorem next (p q : Nat) : Goes M (border p q) (elapsed p q) (border q (p+1)) := by
  have t := (prepare p q).join (iterate p (2*q) 1)
  rw [Nat.add_comm 1 p] at t
  exact t.join (exitCorner p q)
theorem positive (p q : Nat) : 0 < elapsed p q := by unfold elapsed;omega
theorem never : ∀ j c, run M j start = some c → c.q ≠ Z :=
  forever (α := Nat × Nat) M (fun x => border x.1 x.2) (fun x => (x.2,x.1+1))
    (fun x => elapsed x.1 x.2) (fun x => positive x.1 x.2)
    (fun x => next x.1 x.2) (0,3) 188 (by rfl)
#print axioms never

end RightGap
end PairReturns
