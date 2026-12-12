import Window
namespace Audit.Window
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "y" => true
local notation "o" => false

def fill (n : Nat) := List.replicate n true
def headBlock : Bits := [y,y,o,y,y,y]
def mark : Bits := [o,y,o,o,y]
def bit (v : Bool) : Bits := if v then [o,o,y] else [y,y,y]
def encode : Bits → Bits → Bits
  | [], l => l
  | v::w, l => bit v ++ encode w l

def tailBlock (b : Nat) := y::y::y::o::o::fill (3*(b+1))
def edge (l r : Bits) : Frame := ⟨.E,l.tail,l.headD false :: o :: r⟩
def carry (l r : Bits) : Frame := ⟨.C,y::l,r⟩
def readA (l r : Bits) : Frame := ⟨.A,l,r⟩
def hdr (k : Nat) := headBlock ++ List.replicate (2*k) false
def marked (w : Bits) (k : Nat) := mark ++ encode w (hdr k)
def gate (k : Nat) (w : Bits) (h b : Nat) :=
  edge (fill h ++ marked w k) (tailBlock b)

set_option maxHeartbeats 3000000 in
theorem prefix821 :
    Path blankF 821 (edge (encode (fill 6) (fill 2 ++ marked (fill 3) 3)) (tailBlock 0)) := by
  rfl
end Audit.Window
