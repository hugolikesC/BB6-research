import score.Magnitude295

/-!
An exact, total expression for the terminal score in the queue model.
The recursion has a finite bound given by a single Fibonacci number.
Only proved queue paths are evaluated in the correctness statement.
-/
namespace Bell295.ScanScore
set_option autoImplicit false
set_option maxHeartbeats 1600000

def testNext (n v : Nat) (Q : List Nat) : Option Queue :=
  let b := fibB n
  let z := fibB (n+2)
  if v < b then
    some ⟨n,(v+1)::(Q++[small1 n v Q,small2 n v Q]),2⟩
  else if b+2 ≤ v ∧ v+2 ≤ z then
    some ⟨n,(v+1)::(Q++[enter1 v Q,exit1 n v Q]),2⟩
  else if z+1 ≤ v ∧ v+2 ≤ 2*z then
    some ⟨n,(v+1)::(Q++[enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q]),4⟩
  else none

def nextQueue (s : Queue) : Option Queue :=
  let n := s.n
  let x := s.x
  let b := fibB n
  if b+2 ≤ x then
    some ⟨n+1,s.Q++[upV s.Q x],x-b-1⟩
  else if 2 ≤ x ∧ x ≤ b then
    some ⟨n,s.Q++[pair1 n x s.Q,pair2 n x s.Q],x+2⟩
  else match s.Q with
    | [] => none
    | v::Q =>
      if x = b+1 then some ⟨n,Q++[takeV n v Q],v+b+3⟩
      else if x ≠ 1 then none
      else testNext n v Q

def terminalQueue : Nat → Queue → Queue
  | 0,s => s
  | k+1,s => match nextQueue s with
    | none => s
    | some t => terminalQueue k t

def scoreAt (s : Queue) (N : Nat) : Nat := queueScore (terminalQueue (fib (N+4)) s)

private theorem test (n v : Nat) (Q : List Nat) (hn : 3 ≤ n) :
    nextQueue ⟨n,v::Q,1⟩ = testNext n v Q := by
  have a := B_lower n
  simp only [nextQueue]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem faithful {s t : Queue} {E : List Nat} (h : Step s E t) : nextQueue s=some t := by
  cases h with
  | up n x Q hn hx => simp only [nextQueue,if_pos hx]
  | pair n x Q hn lo hi =>
    simp only [nextQueue]
    rw [if_neg (by omega),if_pos ⟨lo,hi⟩]
  | take n v Q hn =>
    simp only [nextQueue]
    rw [if_neg (by omega),if_neg (by omega),if_pos trivial]
  | small n v Q hn hv => simp only [test n v Q hn,testNext,if_pos hv]
  | mid n v Q hn lo hi =>
    rw [test n v Q hn]
    simp only [testNext]
    rw [if_neg (by omega),if_pos ⟨lo,hi⟩]
  | large n v Q hn lo hi =>
    have d : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
    rw [test n v Q hn]
    simp only [testNext]
    rw [if_neg (by omega),if_neg (by omega),if_pos ⟨lo,hi⟩]

theorem stopped {s : Queue} (g : Gate s) : nextQueue s=none := by
  obtain ⟨v,Q,eq,hn,hv⟩ := g
  have d : fibB s.n ≤ fibB (s.n+2) := by rw [fibB]; omega
  rw [eq,test s.n v Q hn]
  simp only [testNext]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem endpoint {s t : Queue} {E : List Nat} {k : Nat}
    (w : Writes s E t) (g : Gate t) (fuel : E.length ≤ k) : terminalQueue k s = t := by
  induction w generalizing k with
  | done s =>
    cases k with
    | zero => rfl
    | succ k => simp only [terminalQueue,stopped g]
  | @next s u t a b h _ ih =>
    have one : 1 ≤ a.length := by cases h <;> simp
    rw [List.length_append] at fuel
    cases k with
    | zero => omega
    | succ k =>
      simp only [terminalQueue,faithful h]
      exact ih g (by omega)

theorem enough {s t : Queue} {E past : List Nat}
    (w : Writes s E t) (g : Gate t) (hist : s.Q++E=past++t.Q) :
    E.length ≤ fib (t.n+4) := by
  obtain ⟨e,path⟩ := w.weighted
  have h := (path.general_terminal g hist).1
  omega

theorem exact_value {s t : Queue} {E past : List Nat}
    (w : Writes s E t) (g : Gate t) (hist : s.Q++E=past++t.Q) :
    scoreAt s t.n = queueScore t := by
  rw [scoreAt,endpoint w g (enough w g hist)]

#print axioms exact_value
end Bell295.ScanScore
