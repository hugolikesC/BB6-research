import Raw295
/-! A computable representation for short runs from the blank tape. A
natural number holds a stack of bits with the nearest cell least significant.
No fixed word size applies. A 0 stack has a blank cell at every distance. -/
namespace Bell295
namespace Packed
set_option autoImplicit false

structure Point where
  q : State
  b : Bool
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def bits (a : Nat) : Bits
  | 0 => a%2 == 1
  | i+1 => bits (a/2) i

theorem empty : bits 0 = black := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => exact ih

def add (b : Bool) (a : Nat) := 2*a + b.toNat

theorem cell (a : Nat) (b : Bool) : bits (add b a) = push b (bits a) := by
  funext i
  cases i with
  | zero =>
    cases b <;> simp [bits,add,push,Nat.add_mod]
  | succ i =>
    have eq : add b a / 2 = a := by cases b <;> simp [add] <;> omega
    rw [bits,eq]; rfl

def decode (p : Point) : Conf := ⟨p.q,p.b,bits p.l,bits p.r⟩

def step (p : Point) : Option Point :=
  match table p.q p.b with
  | none => none
  | some (w,.L,q) => some ⟨q,p.l%2 == 1,p.l/2,add w p.r⟩
  | some (w,.R,q) => some ⟨q,p.r%2 == 1,add w p.l,p.r/2⟩

theorem step_sound (p : Point) : tm (decode p) = (step p).map decode := by
  simp only [tm, step, decode]
  cases table p.q p.b with
  | none => rfl
  | some v =>
    rcases v with ⟨w,d,q⟩
    cases d <;> simp only [Option.map,decode,cell] <;> rfl

def walk : Nat → Point → Option Point
  | 0,p => some p
  | n+1,p => (step p).bind (walk n)

theorem sound (n : Nat) (p : Point) :
    run tm n (decode p) = (walk n p).map decode := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [walk, run, step_sound]
    cases step p with
    | none => rfl
    | some a => exact ih a

theorem witnessed {n : Nat} {p q : Point} (w : walk n p = some q) :
    ReachesIn tm n (decode p) (decode q) := by
  unfold ReachesIn
  rw [sound, w]; rfl

end Packed
end Bell295
