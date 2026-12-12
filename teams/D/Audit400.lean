import Potential400

/-! A separate, integer-indexed semantics for the standard BB machine.
The table is identified by a proved string equality. A single raw step
corresponds to exactly one step of Safe400, even at the halting edge. -/
namespace Audit400
open D400 (State)
open D400.State

inductive Dir | left | right
structure Op where
  ink : Bool
  dir : Dir
  dst : State

def table : State → Bool → Op
  | A, false => ⟨true,  .right, B⟩
  | A, true  => ⟨false, .left,  C⟩
  | B, false => ⟨true,  .right, C⟩
  | B, true  => ⟨false, .right, A⟩
  | C, false => ⟨true,  .left,  D⟩
  | C, true  => ⟨true,  .left,  A⟩
  | D, false => ⟨true,  .right, E⟩
  | D, true  => ⟨true,  .left,  D⟩
  | E, false => ⟨true,  .right, H⟩
  | E, true  => ⟨true,  .right, F⟩
  | F, false => ⟨false, .right, D⟩
  | F, true  => ⟨true,  .right, A⟩
  | H, b     => ⟨b,     .right, H⟩

def letter : State → String
  | A => "A" | B => "B" | C => "C" | D => "D"
  | E => "E" | F => "F" | H => "H"
def render : Op → String
  | ⟨_,_,H⟩ => "---"
  | ⟨b,d,s⟩ => (if b then "1" else "0") ++
      (match d with | .left => "L" | .right => "R") ++ letter s
def row (s) := render (table s false) ++ render (table s true)
def machine := String.intercalate "_" ([A,B,C,D,E,F].map row)
theorem tableID :
    machine = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA" := by decide

abbrev Tape := Int → Bool
structure Raw where
  state : State
  head : Int
  tape : Tape
def initial : Raw := ⟨A,0,fun _ => false⟩
def write (w : Tape) (h : Int) (b : Bool) : Tape := fun x => if x=h then b else w x
def perform (w : Tape) (h : Int) (op : Op) : Raw :=
  ⟨op.dst,(match op.dir with | .left => h-1 | .right => h+1),write w h op.ink⟩
def next (c : Raw) : Raw :=
  match c.state with
  | H => c
  | s => perform c.tape c.head (table s (c.tape c.head))
def execute : Nat → Raw → Raw
  | 0, c => c
  | n+1, c => execute n (next c)

def leftOf (w : Tape) (h : Int) : D400.T := fun i => w (h-1-(i : Int))
def rightOf (w : Tape) (h : Int) : D400.T := fun i => w (h+1+(i : Int))
def view (dir : Dir) (c : Raw) : D400.Cfg :=
  match dir with
  | .right => .R c.state (leftOf c.tape c.head)
      (D400.push (c.tape c.head) (rightOf c.tape c.head))
  | .left => .L c.state (D400.push (c.tape c.head) (leftOf c.tape c.head))
      (rightOf c.tape c.head)

def cut (w : Tape) (h : Int) (op : Op) : D400.Cfg :=
  match op.dir with
  | .right => .R op.dst (D400.push op.ink (leftOf w h)) (rightOf w h)
  | .left => .L op.dst (leftOf w h) (D400.push op.ink (rightOf w h))
theorem move (w : Tape) (h : Int) (op : Op) :
    cut w h op = view op.dir (perform w h op) := by
  cases op with
  | mk b d s =>
    cases d <;> simp only [cut,view,perform,D400.Cfg.L.injEq,D400.Cfg.R.injEq,true_and] <;>
      constructor <;> funext i <;> cases i with
    | zero =>
      simp only [D400.push,leftOf,rightOf,write]
      split <;> first | rfl | (congr 1 <;> omega) | omega
    | succ i =>
      simp only [D400.push,leftOf,rightOf,write]
      split <;> first | rfl | (congr 1 <;> omega) | omega

theorem advance (dir : Dir) (c : Raw) :
    ∃ d, D400.step (view dir c) = view d (next c) := by
  obtain ⟨s,h,w⟩ := c
  have hc : ∀ s, s ≠ H → D400.step (view dir ⟨s,h,w⟩) =
      cut w h (table s (w h)) := by
    have tp (b : Bool) (v : D400.T) : D400.tail (D400.push b v) = v := rfl
    intro q hq
    cases q <;> first | contradiction | (cases dir <;> cases he : w h <;>
      simp [D400.step,D400.act,tp,view,cut,table,he,D400.o,D400.i,D400.push])
  by_cases hs : s=H
  · subst s
    exact ⟨dir,by cases dir <;> rfl⟩
  · refine ⟨(table s (w h)).dir,?_⟩
    rw [hc _ hs,move]
    cases s <;> first | contradiction | rfl
theorem simulate (n : Nat) (dir : Dir) (c : Raw) :
    ∃ d, D400.run n (view dir c) = view d (execute n c) := by
  induction n generalizing dir c with
  | zero => exact ⟨dir,rfl⟩
  | succ n ih =>
    obtain ⟨d,hd⟩ := advance dir c
    rw [D400.run,hd]
    exact ih _ _
theorem initialView :
    view .right initial = D400.Cfg.R A D400.blank D400.blank := by
  change D400.Cfg.R A D400.blank (D400.o D400.blank) = _
  rw [D400.oblank]

/-- No finite number of transitions reaches the halt on the ordinary
integer tape starting at position zero. -/
theorem neverHalt (n : Nat) : (execute n initial).state ≠ H := by
  intro hh
  obtain ⟨d,hd⟩ := simulate n .right initial
  rw [initialView] at hd
  apply D400.nonhalting n
  rw [hd]
  cases d <;> simp [view,hh,D400.halted]

theorem classification :
    machine = "1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA" ∧
    ∀ n, (execute n initial).state ≠ H := ⟨tableID,neverHalt⟩
#print axioms classification
end Audit400
