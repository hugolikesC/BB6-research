import Raw136
/-! A round trip of a list of positive labels on arbitrary tails. -/
namespace Bell136
open Bell295
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def ys : List Nat → Bits → Bits
  | [],r => r
  | k::ks,r => Y k (ys ks r)

def zeros : Nat → Bits → Bits
  | 0,x => x
  | n+1,x => o (zeros n x)

theorem pairs_right (r : Bits) (n : Nat) : pairs n (i (o r)) = pairs (n+1) r := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg (fun t => i (o t)) h

theorem Usweep (x r : Bits) (n : Nat) :
    Go (10*n) (U (ones (2*n) x) r) (U x (pairs n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n h =>
    have u := (U11 (ones (2*n) x) r).trans (h (i (o r)))
    rw [pairs_right] at u
    rw [show 10*(n+1) = 10+10*n by omega, show 2*(n+1)=2*n+2 by omega]
    exact u

/-- Crossing a regular left group restores its label immediately behind Y₁. -/
theorem restore (x r : Bits) (k : Nat) :
    Go (10*k+5) (U (ones (2*k+1) (o (o x))) (Y 1 r))
      (U x (Y 1 (Y (k+1) r))) := by
  have z : ones (2*k+1) (o (o x)) = ones (2*k) (i (o (o x))) := by
    generalize 2*k = n
    induction n with
    | zero => rfl
    | succ n e => exact congrArg i e
  rw [z]
  have a := Usweep (i (o (o x))) (Y 1 r) k
  have eq : pairs k (Y 1 r) = Y (k+1) r := pairs_right (i r) k
  rw [eq] at a
  exact a.trans (U10 x (Y (k+1) r) 0)

/-- The machine traverses the entire word, then returns it intact. -/
theorem cancel (x r : Bits) (w : List Nat) (pos : ∀ k ∈ w, 0 < k) :
    Go (12*w.sum+11)
      (D (ones 3 x) (ys w (ones 3 r)))
      (U (i x) (Y 1 (ys w r))) := by
  induction w generalizing x with
  | nil => rfl
  | cons k w ih =>
    have hk : 0 < k := pos k (by simp)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    have hw : ∀ k ∈ w, 0 < k := fun k h => pos k (by simp [h])
    have a := Dsweep (i x) (ys w (ones 3 r)) (j+1)
    rw [show 2*(j+1)+1=2*j+3 by omega] at a
    have b := a.trans (ih (ones (2*j) (o (o (i x)))) hw)
    have c := b.trans (restore (i x) (ys w r) j)
    rw [List.sum_cons,show 12*(j+1+w.sum)+11 =
      5+2*(j+1)+(12*w.sum+11)+(10*j+5) by omega]
    exact c

/-- Consecutive 000 and 111 windows can be consumed on each pass. -/
theorem once (x r : Bits) (w : List Nat) (pos : ∀ k ∈ w, 0 < k) :
    Go (12*w.sum+19)
      (D (ones 3 (zeros 3 x)) (ys w (ones 3 r)))
      (D (ones 3 x) (ys (1::1::w) r)) := by
  have a := cancel (zeros 3 x) r w pos
  have b := a.trans (U10 (o x) (Y 1 (ys w r)) 0)
  exact b.trans (U0 x (Y 1 (Y 1 (ys w r))))

def addPairs : Nat → List Nat → List Nat
  | 0, w => w
  | m+1, w => addPairs m (1::1::w)

theorem time_succ (m s : Nat) :
    (m+1)*(12*(m+1)+12*s+7) = 12*s+19 + m*(12*m+12*(1+(1+s))+7) := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

/-- Exact simulated clock, arbitrary length, arbitrary unobserved tails. -/
theorem batch (x r : Bits) (w : List Nat) (pos : ∀ k ∈ w, 0 < k) (m : Nat) :
    Go (m*(12*m+12*w.sum+7))
      (D (ones 3 (zeros (3*m) x)) (ys w (ones (3*m) r)))
      (D (ones 3 x) (ys (addPairs m w) r)) := by
  induction m generalizing w with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ m ih =>
    have hp : ∀ k ∈ (1::1::w), 0 < k := by
      intro k h
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · decide
      · decide
      · exact pos k h
    have a := once (zeros (3*m) x) (ones (3*m) r) w pos
    have b := ih (1::1::w) hp
    rw [List.sum_cons,List.sum_cons] at b
    rw [time_succ,show 3*(m+1)=3*m+3 by omega]
    exact a.trans b

theorem no_early_halt {c d : Conf} {n : Nat} (h : Go n c d) :
    ∀ j < n, ∀ a, Go j c a → a.q ≠ .Z := by
  intro j hj a ha eq
  have ez : machine a = none := by simp [machine,eq,tab]
  unfold Go ReachesIn at h ha
  rw [show n=j+(n-j-1+1) by omega,run_add,ha] at h
  change run machine (n-j-1+1) a = some d at h
  rw [run,ez] at h
  contradiction

#print axioms cancel
#print axioms batch
#print axioms no_early_halt
end Bell136
