import Antihydra

/- Binary six-state tables from the 29 November 2026 holdout list,
   one-based lines 33, 446 and 468. Source and snapshot hash are in RESULT.md. -/
namespace RawReview
open Antihydra (Q)
inductive Op where | L (bit : Bool) (next : Q) | R (bit : Bool) (next : Q)
abbrev Table := Q → Bool → Op

def code33 : Table
  | .A, false => .R true .B
  | .A, true => .R true .A
  | .B, false => .L false .C
  | .B, true => .L true .E
  | .C, false => .L true .D
  | .C, true => .L true .C
  | .D, false => .L true .A
  | .D, true => .L false .B
  | .E, false => .L true .F
  | .E, true => .R true .E
  | .F, false => .R true .Z
  | .F, true => .R false .A
  | .Z, bit => .R bit .Z

def code446 : Table
  | .A, false => .R true .B
  | .A, true => .R true .C
  | .B, false => .L true .C
  | .B, true => .L true .C
  | .C, false => .R true .E
  | .C, true => .L false .D
  | .D, false => .L true .B
  | .D, true => .R true .F
  | .E, false => .R true .Z
  | .E, true => .R true .A
  | .F, false => .R false .D
  | .F, true => .R true .D
  | .Z, bit => .R bit .Z

def code468 : Table
  | .A, false => .R true .B
  | .A, true => .R true .B
  | .B, false => .L true .C
  | .B, true => .R false .E
  | .C, false => .R true .Z
  | .C, true => .L true .D
  | .D, false => .R false .A
  | .D, true => .L true .B
  | .E, false => .R true .A
  | .E, true => .L true .F
  | .F, false => .L false .E
  | .F, true => .L true .E
  | .Z, bit => .R bit .Z

/- The table identifiers are literal input data. Read one three-character
   instruction at a time. A missing action is represented by 1RZ and the
   absolute model absorbs state Z before its table can be queried. -/
namespace Printed

private def index : Q → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5 | .Z => 6

private def target : Char → Option Q
  | 'A' => some .A | 'B' => some .B | 'C' => some .C
  | 'D' => some .D | 'E' => some .E | 'F' => some .F
  | _ => none

private def digit : Char → Option Bool
  | '0' => some false | '1' => some true | _ => none

def decode : List Char → Option Op
  | ['-', '-', '-'] => some (.R true .Z)
  | [w, side, q] => do
    let b ← digit w
    let q' ← target q
    match side with
    | 'L' => some (.L b q')
    | 'R' => some (.R b q')
    | _ => none
  | _ => none

def readOp (s : String) (q : Q) (b : Bool) : Option Op :=
  let start := 7 * index q + if b then 3 else 0
  decode ((s.toList.drop start).take 3)

def Matches (s : String) (t : Table) : Prop :=
  s.toList.length = 41 ∧
  ([6, 13, 20, 27, 34].map fun i : Nat => s.toList[i]?) = List.replicate 5 (some '_') ∧
  ∀ q b, q ≠ .Z → readOp s q b = some (t q b)

def id33 : String := "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA"

theorem matches33 : Matches id33 code33 := by
  refine ⟨rfl, rfl, ?_⟩
  intro q b live
  cases q <;> cases b <;> first | rfl | contradiction

def id446 : String := "1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD"

theorem matches446 : Matches id446 code446 := by
  refine ⟨rfl, rfl, ?_⟩
  intro q b live
  cases q <;> cases b <;> first | rfl | contradiction

def id468 : String := "1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE"

theorem matches468 : Matches id468 code468 := by
  refine ⟨rfl, rfl, ?_⟩
  intro q b live
  cases q <;> cases b <;> first | rfl | contradiction

#print axioms matches33
#print axioms matches446
#print axioms matches468
end Printed
end RawReview
