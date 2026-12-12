import score.Magnitude295

/-!
Concrete ratio intervals for the two seeds. The estimates here are
hypotheses. Proving them for the numerical traces requires the producer
and logarithmic estimates in the separate arithmetic verification.
-/
namespace Bell295
set_option autoImplicit false
set_option maxHeartbeats 1500000

def origin125 : Queue := ⟨2,[4,12,26,49],6⟩

theorem valid_origin125 : Valid origin125 := by
  simp [Valid,origin125] <;> omega

/-- All endpoints are integer thousandths. Write U=2^r, q for the scaled
anchor sum and F for the terminal Fibonacci number. The first two bounds
control F/q and the next two control q/U. The next pair controls D/q,
where D sums only consumed originals. -/
def Ratios (s : Queue) (past : List Nat) (r q f₀ f₁ a₀ a₁ : Nat) :=
  f₀*q ≤ 1000*fib (s.n+4) ∧ 1000*fib (s.n+4) ≤ f₁*q ∧
  a₀*2^r ≤ 1000*q ∧ 1000*q ≤ a₁*2^r ∧
  999*q ≤ 1000*past.sum ∧ 1000*past.sum ≤ 1001*q ∧
  1000*(s.n + past.length + 100) ≤ 2^r

def Ratios295 (s : Queue) (past : List Nat) (r q : Nat) :=
  Ratios s past r q 1890 1911 1515 1516

def Ratios125 (s : Queue) (past : List Nat) (r q : Nat) :=
  Ratios s past r q 1375 1380 1480 1481

theorem Ratios295.bounds {s : Queue} {past : List Nat} {r q : Nat}
    (h : Ratios295 s past r q) : ScaleBounds seed s past (r+2) := by
  unfold Ratios295 Ratios at h
  change 0<r+2 ∧ 1 ≤ 46 ∧ 46 ≤ 256 ∧
    2^(r+2) + 3*(8 + past.sum + s.n + 2*past.length) ≤ 3*fib (s.n+4) + 1 + 2*2 ∧
    3*fib (s.n+4) + 1 + 2*(s.n+12) ≤
      2*2^(r+2) + 3*(8 + past.sum) + 4*past.length + s.n
  rw [Nat.pow_add 2 r 2,show (2:Nat)^2=4 by decide]
  omega

theorem Ratios125.bounds {s : Queue} {past : List Nat} {r q : Nat}
    (h : Ratios125 s past r q) : ScaleBounds origin125 s past r := by
  unfold Ratios125 Ratios at h
  change 0<r ∧ 1 ≤ 91 ∧ 91 ≤ 256 ∧
    2^r + 3*(13 + past.sum + s.n + 2*past.length) ≤ 3*fib (s.n+4) + 2 + 2*3 ∧
    3*fib (s.n+4) + 2 + 2*(s.n+12) ≤ 2*2^r + 3*(13 + past.sum) + 4*past.length + s.n
  have pos : 0<r := by
    by_cases e : r=0
    · subst r
      rw [Nat.pow_zero] at h
      omega
    omega
  omega

theorem scale295 {s : Queue} {E past : List Nat} {r q k : Nat}
    (trace : Writes seed E s) (gate : Gate s) (hist : seed.Q ++ E = past ++ s.Q)
    (evidence : Ratios295 s past r q) (near : NearScore s k) :
    BinaryScale k (r+2) :=
  trace.scale valid_seed gate hist evidence.bounds near

theorem scale125 {s : Queue} {E past : List Nat} {r q k : Nat}
    (trace : Writes origin125 E s) (gate : Gate s)
    (hist : origin125.Q ++ E = past ++ s.Q)
    (evidence : Ratios125 s past r q) (near : NearScore s k) :
    BinaryScale k r :=
  trace.scale valid_origin125 gate hist evidence.bounds near

theorem magnitude295 {s : Queue} {E past : List Nat} {r q : Nat}
    (trace : Writes seed E s) (gate : Gate s) (hist : seed.Q ++ E = past ++ s.Q)
    (evidence : Ratios295 s past r q) :
    ∃ n d, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧
      HasScore d (queueScore s) ∧ queueScore s ≤ n ∧ BinaryScale (queueScore s) (r+2) := by
  obtain ⟨n,d,_,first,reach,z,score⟩ := from_queue_scored trace gate
  exact ⟨n,d,first,reach,z,score,score.le_steps reach,
    scale295 trace gate hist evidence (by unfold NearScore; omega)⟩

theorem magnitude125 {s : Queue} {E past : List Nat} {r q : Nat}
    (trace : Writes origin125 E s) (gate : Gate s)
    (hist : origin125.Q ++ E = past ++ s.Q)
    (evidence : Ratios125 s past r q) :
    ∃ n d, ReachesIn tm n (queueEncode origin125) d ∧ d.q = .Z ∧
      HasScore d (queueScore s) ∧ BinaryScale (queueScore s) r := by
  obtain ⟨n,head⟩ := trace.raw valid_origin125
  obtain ⟨d,m,_,tail,z,score⟩ := gate.raw_scored (trace.valid valid_origin125)
  exact ⟨n+m,d,head.trans tail,z,score,
    scale125 trace gate hist evidence (by unfold NearScore; omega)⟩

#print axioms magnitude295
#print axioms magnitude125
end Bell295
