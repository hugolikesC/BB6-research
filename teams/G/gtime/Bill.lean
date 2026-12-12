import gtime.Branches

/-! Exact row cost, oldest-first at the public queue interface.
An empty optional continuation represents the gate. A value of zero
on a missing input will only be used when the step conditions fail. -/
namespace Bell295.Clock
set_option autoImplicit false

def scanFee (A : List Nat) (x : Nat) := 20*(A.sum+x)+14*A.length+28
def zFee (A : List Nat) (x : Nat) := 13*(A++[x]).sum+8*(A++[x]).length+13

def upFee (n : Nat) (A : List Nat) (x : Nat) :=
  scanFee A x + upB n A x

def takeFee (k : Nat) (A : List Nat) (v : Nat) :=
  let a0 := (A++[v]).sum + fibB (k+4) - 1
  let y := v + fibB (k+3) + 1
  scanFee (A++[v]) (fibB (k+2)+1) + (takeB k A v +
    (zFee (a0::A) y + zExit (k+1) a0 A y))

def pairFee (k x : Nat) (Q : List Nat) :=
  scanFee Q.reverse x + (downB k Q.reverse x +
    upFee (k+1) (pair1 (k+2) x Q :: Q.reverse) (x+fibB (k+1)+3))

def smallFee (k v : Nat) (Q : List Nat) :=
  scanFee (Q.reverse++[v]) 1 + (smallB k Q.reverse v +
    upFee (k+1) (small1 (k+2) v Q :: (Q.reverse++[v+1])) (fibB (k+1)+3))

def firstFee (k v : Nat) (Q : List Nat) :=
  scanFee (Q.reverse++[v]) 1 + (enterB k Q.reverse v +
    scanFee (oneList v Q) (v-fibB (k+2)))

def secondFee (k v : Nat) (Q : List Nat) :=
  firstFee k v Q + (m1Upper k (oneList v Q) (v-fibB (k+2)) +
    scanFee (twoList k v Q) (v-fibB (k+4)+1))

def midFee (k v : Nat) (Q : List Nat) :=
  firstFee k v Q + m1Exit k (oneList v Q) (v-fibB (k+2))

def largeFee (k v : Nat) (Q : List Nat) :=
  secondFee k v Q + (m2Exit k (twoList k v Q) (v-fibB (k+4)+1) +
    upFee (k+1) (exit2 (k+2) v Q :: (twoList k v Q++[v+1])) (fibB (k+1)+5))

def gateFee (k v : Nat) (Q : List Nat) :=
  secondFee k v Q + finalB k (twoList k v Q) (v-fibB (k+4)+1) + 2

def zeroRow (k v : Nat) (Q : List Nat) : Nat × Option Queue :=
  let n := k+2
  let b := fibB n
  let z := fibB (k+4)
  if v < b then
    (smallFee k v Q, some ⟨n,(v+1)::(Q++[small1 n v Q,small2 n v Q]),2⟩)
  else if b+2 ≤ v ∧ v+2 ≤ z then
    (midFee k v Q, some ⟨n,(v+1)::(Q++[enter1 v Q,exit1 n v Q]),2⟩)
  else if z+1 ≤ v ∧ v+2 ≤ 2*z then
    (largeFee k v Q, some ⟨n,(v+1)::(Q++[enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q]),4⟩)
  else if 2*z ≤ v then (gateFee k v Q, none)
  else (0,none)


/-- The clock uses no head configurations or raw transitions. -/
def row (s : Queue) : Nat × Option Queue :=
  let n := s.n
  let x := s.x
  let k := n-2
  let b := fibB n
  if b+2 ≤ x then (upFee n s.Q.reverse x, some ⟨n+1,s.Q++[upV s.Q x],x-b-1⟩)
  else if 2 ≤ x ∧ x ≤ b then
    (pairFee k x s.Q, some ⟨n,s.Q++[pair1 n x s.Q,pair2 n x s.Q],x+2⟩)
  else match s.Q with
    | [] => (0,none)
    | v::Q =>
      if x = b+1 then (takeFee k Q.reverse v, some ⟨n,Q++[takeV n v Q],v+b+3⟩)
      else if x ≠ 1 then (0,none)
      else zeroRow k v Q

/-- A budget of k complete rows with one terminal inspection. -/
def elapsed : Nat → Queue → Nat
| 0,s => (row s).1
| k+1,s =>
    match row s with
    | (t,none) => t
    | (t,some s') => t + elapsed k s'

end Bell295.Clock
