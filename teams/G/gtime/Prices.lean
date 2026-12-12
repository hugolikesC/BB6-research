import Transfer295

/-!
Exact clocks for the word sweeps of line 295. The first index in Paid
retains the group's minimum, including the weaker intermediate estimates.
The second is the exact number of steps on the literal table.
-/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Paid (minimum time : Nat) (a b : BaseState) : Prop :=
  minimum ≤ time ∧ ReachesIn tm time (baseEncode a) (baseEncode b)

theorem Paid.refl (a : BaseState) : Paid 0 0 a a := ⟨Nat.le_refl _,rfl⟩

theorem Paid.of_reachesIn {n : Nat} {a b : BaseState}
    (h : ReachesIn tm n (baseEncode a) (baseEncode b)) : Paid n n a b :=
  ⟨Nat.le_refl _,h⟩

theorem Paid.mono {a b t : Nat} {c d : BaseState} (le : a ≤ b) (h : Paid b t c d) :
    Paid a t c d := ⟨Nat.le_trans le h.1,h.2⟩

theorem Paid.trans {a b t u : Nat} {c d e : BaseState} (p : Paid a t c d)
    (q : Paid b u d e) : Paid (a+b) (t+u) c e :=
  ⟨Nat.add_le_add p.1 q.1,p.2.trans q.2⟩

theorem Paid.cast_dst {a t : Nat} {c d e : BaseState} (h : Paid a t c d) (eq : d=e) :
    Paid a t c e := eq ▸ h

theorem Paid.finish {a b t u : Nat} {c d : BaseState}
    (p : Paid b t c d) (le : a ≤ b) (cost : t = u) : Paid a u c d :=
  cost ▸ p.mono le

def moment : List Nat → Nat
| [] => 0
| _::xs => xs.sum + moment xs

theorem moment_snoc (xs : List Nat) (v : Nat) :
    moment (xs ++ [v]) = moment xs + xs.length*v := by
  induction xs with
  | nil => simp [moment]
  | cons x xs ih =>
    simp only [List.cons_append,moment,raw_sum_append,List.sum_cons,List.sum_nil,
      ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def climb : Nat → Nat
| 0 => 159
| 1 => 412
| n+2 => climb n + 50*fibB (n+2)*fibB (n+2) + 152*fibB (n+2) + 57*fibB (n+1) + 224

def hub (d p : Nat) (A : List Nat) :=
  d*(50*(p+A.sum)+44*A.length+93)+50*d*d

def sub (d p : Nat) (A : List Nat) :=
  d*(50*(p+A.sum)+44*A.length+39)+50*d*d

def core (a : Nat) (A : List Nat) := 50*(a+A.sum)+44*A.length+42

def eat (A : List Nat) :=
  50*A.sum*A.sum + 63*A.sum + 44*moment A + 6*A.length + 15

def eatMore (H c : Nat) (ms vs : List Nat) :=
  50*vs.sum*vs.sum + (50*(H+ms.sum+c)+44*ms.length+157)*vs.sum +
    44*moment vs + 6*vs.length

def drainMore (p : Nat) (ms vs : List Nat) :=
  50*vs.sum*vs.sum + (50*(p+ms.sum)+44*ms.length+137)*vs.sum + 44*moment vs

def drain (H : Nat) (A : List Nat) :=
  50*(H+A.sum)*(H+A.sum) + 93*H + 137*A.sum + 44*moment A

def turn (A : List Nat) (c : Nat) := 35*(A.sum+c)+36*A.length+71
def swing (c : Nat) := 20*c+49
def wrap (c : Nat) := 13*c+21
def chain (A : List Nat) (H c : Nat) := 37*(A.sum+H+c)+36*A.length+87

def finishHub (k d p c : Nat) (A : List Nat) :=
  hub d p (A++[c]) + (16 + (13*(p+d+1) + (8 + ((13*A.sum+8*A.length) +
    (wrap (c+d) + (climb k + (swing (fibB (k+1)+1) + chain A (p+d+1) (c+d-fibB k-1))))))))

def finishM2 (k p c : Nat) (ms : List Nat) :=
  (13*(p+(c+1)+ms.sum)+8*ms.length+37) + (713 + (turn ((p+1)::ms) c +
    (drain (p+1) (ms++[c]) + finishHub k (fibB (k+2)-3)
      (2*(p+1)+(ms++[c]).sum) 6 (ms++[c]))))

end Bell295.Clock
