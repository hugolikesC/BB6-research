from independent295 import *
q=producer()[2]
L=log2floor(q)
C=L+A-5*M
with open("Geo295.lean", "w") as fp:
    def put(*s): print(*s,file=fp)
    put("""import reader.Control295
import reader.Ghost295
import writer.Interface

/-! Fixed-point reader and statement of the comparison result. -/
namespace Check295
open Bell295 Bell295.Writer
set_option autoImplicit false
""")
    for name,x in [('P',P),('M',M),('A',A),('D3',D[3]),('D7',D[7]),('C',C),('L',L)]:
        put(f'def {name} : Int := {x}\n')
    put(f'def q : Nat := {q}\n')
    put("""def H : Nat := 2^850

def phase (n e : Nat) : Int := (n:Int)*M - C - (e:Int)*P

def cuts (bits : Nat) (y : Int) : Nat :=
  if bits=1 then (if y < M then 2 else 1)
  else if bits=2 then
    (if y < D3-M then 3 else if y < D3+M then 2 else 1)
  else
    (if y < D7-2*M-A then 5 else if y < D7-M-P then 4
    else if y < D7-M then 3 else if y < D7+M then 2 else 1)

def hit (bits t : Nat) (y : Int) : Prop :=
  bits = 3 ∧ 0 < t ∧ y < (t:Int)*M + (D7-M-P)

instance (b t : Nat) (y : Int) : Decidable (hit b t y) := by
  unfold hit
  infer_instance

def Classified (n t e b v : Nat) : Prop :=
  let y := phase n e
  let k := cuts b y
  (1 ≤ k ∧ k ≤ 5) ∧ y + (k:Int)*M ≥ (b:Int)*P ∧ Cross n t v (n+k) ∧
  (hit b t y → 2*fibB (n-t+1+2) ≤ v) ∧
  (¬hit b t y → ∀ j, j<t → Clear (n-t+1+j) (v+j))

def Comparison : Prop :=
  ∀ {n t e margin v : Nat} {m : Mark},
    7000 ≤ n → n+100 ≤ H → t ≤ 2 → (1 ≤ m.bits ∧ m.bits ≤ 3) →
    margin ≤ H → Covers q margin e m v → (t : Int)*M ≤ phase n e →
    Classified n t e m.bits v

end Check295""")
