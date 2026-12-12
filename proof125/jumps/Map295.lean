import Geo295
import reader.Tax295

namespace Check295
open Bell295 Bell295.Writer
set_option autoImplicit false

structure Cursor where
  r : Nat
  y : Int
  t : Nat
  deriving Repr, DecidableEq

def tick (b u : Nat) (s : Cursor) : Cursor :=
  let k := cuts b s.y
  let d := Bell295.tax ((s.r+k+3*u)%6)
  ⟨(s.r+k+3*u+d)%6, s.y+(↑(k+d):Int)*M-(b:Int)*P, d⟩

inductive Pass : Cursor → List Mark → Prop
| stop {s : Cursor} {m : Mark} {ms : List Mark}
    (bits : 1 ≤ m.bits ∧ m.bits ≤ 3) (halt : hit m.bits s.t s.y) :
    Pass s (m::ms)
| read {s : Cursor} {m : Mark} {ms : List Mark}
    (bits : 1 ≤ m.bits ∧ m.bits ≤ 3) (safe : ¬hit m.bits s.t s.y)
    (tail : Pass (tick m.bits m.odd s) ms) :
    Pass s (m::ms)

def start : Cursor := ⟨Bell295.phase 48586 1, Check295.phase 48586 0, 1⟩
def pair (u : Nat) (s : Cursor) := tick 1 u (tick 2 u s)

def walk (u : Nat) : Nat → Cursor → Cursor
| 0, s => s
| k+1, s => walk u k (pair u s)

end Check295
