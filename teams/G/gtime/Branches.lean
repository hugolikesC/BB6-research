import gtime.Rates

/-! Exact charges at the intermediate S, Z, M1 and M2 turns. The argument
k refers to level k+2, so the adjacent thresholds are B(k+1) through B(k+4).
Every list in the time function is newest first. -/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem turn_split {ms A : List Nat} {c H : Nat} (cut : ms ++ [c] = H :: A) :
    turn ms c = turn A H := by
  have a := congrArg List.sum cut
  have b := congrArg List.length cut
  simp only [raw_sum_append,List.sum_nil,List.sum_cons,List.length_cons,
    List.length_append,List.length_nil] at a b
  unfold turn
  omega

def bChain (A : List Nat) (x : Nat) := 20*(A.sum+x)+14*A.length+49

def towardZ (H a p : Nat) (A : List Nat) :=
  (20*p+152) + chain A H a + hub (p+1) H (A++[a+1])

def upB (n : Nat) (A : List Nat) (x : Nat) :=
  eat (A++[x-1]) + climb n + swing (fibB (n+1)+1) +
    chain A (A.sum+(x-1)-1) (x-fibB n-2)

def zExit (n v : Nat) (A : List Nat) (x : Nat) :=
  climb n + swing (fibB (n+1)+1) + chain A v (x-fibB n-1)

def takeMid (k : Nat) (A : List Nat) :=
  let b := fibB (k+2)
  eat (A++[b]) + sub b 1 [] + wrap (1+2*b) + climb k +
    swing (fibB (k+1)+1) + 37*fibB (k+3)

def takeB (k : Nat) (A : List Nat) (v : Nat) :=
  takeMid k (A++[v]) +
    towardZ ((A++[v]).sum+fibB (k+2)-1) (v-1) (fibB (k+3)) A

def downB (k : Nat) (A : List Nat) (x : Nat) :=
  let b := fibB (k+2)
  let H := A.sum+(x-1)-1
  let p := 2*H+A.sum
  let t := eat (A++[x-1])+sub (x-1) 1 []+core (2*x-1) []+47+
    turn A H+drain H A
  if x < b then t+core (2*x+1) []+finishHub k (b-x-1) p (2*x+2) A
  else t+wrap (2*b+1)+climb k+swing (fibB (k+1)+1)+37*fibB (k+3)+16

def zeroClimb (k : Nat) :=
  let b := fibB (k+2)
  let a := fibB (k+1)
  13*b+8+wrap (b+1)+climb k+swing (a+1)+37*(a+2)+73+37*(b-1)

def zeroMid (k : Nat) (A : List Nat) (v : Nat) :=
  eat (A++[v])+197+sub (fibB (k+2)-1) 1 [2]+zeroClimb k

def enterB (k : Nat) (A : List Nat) (v : Nat) :=
  zeroMid k A v + 47 + bChain [fibB (k+2)+1] (fibB (k+1)+2) +
    chain A (A.sum+v-1) (v-fibB (k+2)-1)

def smallB (k : Nat) (A : List Nat) (v : Nat) :=
  let H := A.sum+v-1
  let b := fibB (k+2)
  let t := eat (A++[v])+197+sub (v-1) 1 [2]+core v [v+1]+47+
    turn A H+drain H A
  if v < b-1 then
    t+core (v+1) [v+2]+finishHub k (b-v-2) (2*H+A.sum) (v+3) (A++[v+1])
  else t+zeroClimb k+16

def subOne (a : Nat) := 50*a+70
def subTwo (a : Nat) := 50*a+200
def stepOne (p m : Nat) (A : List Nat) := 50*(p+m+A.sum)+44*A.length+265
def stepTwo (p m : Nat) (A : List Nat) := 50*(p+m+A.sum)+44*A.length+345

def m1Climb (k : Nat) :=
  let a := fibB (k+1)
  let b := fibB (k+2)
  let c := fibB (k+3)
  13*(b+c+1)+8+wrap (a+2)+climb (k+1)+swing (b+1)+37+73+37*(b+c)

def m1Mid (k : Nat) (A : List Nat) (x : Nat) :=
  let a := fibB (k+1)
  let b := fibB (k+2)
  eat (A++[x-1])+sub b 1 []+subOne (1+2*b)+47+subTwo (2*b+1)+47+
    sub a (2*b+3) [2]+m1Climb k

def m1Upper (k : Nat) (A : List Nat) (x : Nat) :=
  m1Mid k A x+47+bChain [fibB (k+4)] 1+chain A (A.sum+(x-1)-1) (x-fibB (k+3)-2)

def m1Exit (k : Nat) (A : List Nat) (x : Nat) :=
  let a := fibB (k+1)
  let b := fibB (k+2)
  let c := fibB (k+3)
  let H := A.sum+(x-1)-1
  let p := 2*H+A.sum
  let B := A++[x+b+1]
  let t := eat (A++[x-1])+turn A H+drain H A
  if x < b then
    let q := p+(b-x-1)
    t+sub (x-1) 1 []+core (2*x-1) []+47+core (2*x+1) []+
      hub (b-x-1) p (A++[2*x+2])+stepOne q (x+b) A+stepTwo (q+1) (x+b) A+
      finishHub (k+1) a (q+2) 2 B
  else if x = b then
    t+sub (b-1) 1 []+core (2*b-1) []+47+subOne (2*b+1)+stepTwo p (2*b) A+
      finishHub (k+1) a (p+1) 2 B
  else
    let t' := t+sub b 1 []+subOne (2*b+1)+47+subTwo (2*b+1)
    if x = b+1 then t'+finishHub (k+1) a p 2 B
    else if x = b+2 then
      t'+47+core (2*b+3) [2]+finishHub (k+1) (a-1) p 3 B
    else
      let u := t'+47+sub (x-b-3) (2*b+3) [2]+core (b+x) [x-b-1]+47
      if x < c then u+core (b+x+1) [x-b]+finishHub (k+1) (c-x-1) p (x-b+1) B
      else u+m1Climb k+16

def finalB (k : Nat) (A : List Nat) (x : Nat) :=
  let z := fibB (k+4)
  eat (A++[x-1])+sub (z-1) 1 []+subOne (2*z-1)+47+13*(2*z+1)+713+10+15*(2*z)

def m2Exit (k : Nat) (A : List Nat) (x : Nat) :=
  let z := fibB (k+4)
  let H := A.sum+(x-1)-1
  let p := 2*H+A.sum
  let t := eat (A++[x-1])+sub (x-1) 1 []+core (2*x-1) []+47+turn A H+drain H A
  if x < z-1 then
    t+core (2*x+1) []+hub (z-x-2) p (A++[2*x+2])+
      stepOne (p+(z-x-2)) (z+x-1) A+finishM2 k (p+(z-x-1)) (z+x) A
  else t+subOne (2*z-1)+finishM2 k p (z+x) A

end Bell295.Clock
