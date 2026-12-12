import Transfer295

/-! Number of marked cells at the final transition. -/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def tailOnes : Nat → Nat
  | 0 => 3
  | 1 => 7
  | n+2 => fibB (n+2) + 4 + tailOnes n

def queueScore (s : Queue) :=
  16*s.Q.sum - 4*fibB s.n + s.Q.length + 17 + tailOnes s.n

/-- At a gate the displayed subtraction in queueScore never truncates. -/
theorem Gate.score_balance {s : Queue} (g : Gate s) :
    queueScore s + 4*fibB s.n = 16*s.Q.sum + s.Q.length + 17 + tailOnes s.n := by
  rcases s with ⟨n,A,x⟩
  obtain ⟨v,Q,he,_,hv⟩ := g
  change 2*fibB (n+2) ≤ v at hv
  change Queue.mk n A x = ⟨n,v::Q,1⟩ at he
  cases he
  have le : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
  simp only [queueScore,List.sum_cons,List.length_cons]
  omega

def bitMark (b : Bool) := if b then 1 else 0

def marks : Bits → Nat → Nat
  | _, 0 => 0
  | xs, n+1 => bitMark (xs 0) + marks (drop1 xs) n

/-- A finite-support score on the actual infinite tape. Every sufficiently
large symmetric window has exactly k marked cells, and the bits on both
sides beyond that window are blank. The head cell is counted once. -/
def HasScore (c : Conf) (k : Nat) :=
  ∃ radius, ∀ n, radius ≤ n →
    marks c.left n + bitMark c.here + marks c.right n = k ∧
    c.left n = false ∧ c.right n = false

theorem HasScore.unique {c : Conf} {k j : Nat} (a : HasScore c k) (b : HasScore c j) :
    k=j := by
  obtain ⟨r,a⟩ := a
  obtain ⟨s,b⟩ := b
  exact (a (r+s) (by omega)).1.symm.trans (b (r+s) (by omega)).1

private def Count (xs : Bits) (k : Nat) :=
  ∃ radius, ∀ n, radius ≤ n → marks xs n = k ∧ xs n = false

private theorem black_count : Count black 0 := by
  refine ⟨0,?_⟩
  intro n hn
  clear hn
  refine ⟨?_,rfl⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + marks black n = 0
    rw [ih,Nat.zero_add]

private theorem Count.put {xs : Bits} {k : Nat} (h : Count xs k) (b : Bool) :
    Count (push b xs) (bitMark b+k) := by
  obtain ⟨r,h⟩ := h
  refine ⟨r+1,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨eq,off⟩ := h n (by omega)
    refine ⟨?_,off⟩
    change bitMark b + marks xs n = bitMark b+k
    rw [eq]

private theorem Count.off {xs : Bits} {k : Nat} (h : Count xs k) :
    Count (push false xs) k := by
  have t : Count (push false xs) (0+k) := h.put false
  rw [Nat.zero_add] at t
  exact t

private theorem Count.on {xs : Bits} {k : Nat} (h : Count xs k) :
    Count (push true xs) (1+k) := h.put true

private theorem Count.zeros {xs : Bits} {k : Nat} (h : Count xs k) (n : Nat) :
    Count (many false n xs) k := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.off

private theorem Count.ones {xs : Bits} {k : Nat} (h : Count xs k) (n : Nat) :
    Count (many true n xs) (n+k) := by
  induction n with
  | zero => rw [Nat.zero_add]; exact h
  | succ n ih => rw [show n.succ+k=1+(n+k) by omega]; exact ih.on

private def lCount : BaseL → Nat
  | [] => 0
  | (_,k)::L => k+1+lCount L

private def rCount : BaseR → Nat
  | [] => 0
  | .r1 _ :: R => 1+rCount R
  | .r2 :: R => 1+(1+rCount R)
  | .r3 :: R => 1+(1+(1+rCount R))

private theorem lWord_count (L : BaseL) : Count (Lword L) (lCount L) := by
  induction L with
  | nil => exact black_count
  | cons a L ih =>
    rcases a with ⟨z,k⟩
    exact (ih.off.ones (k+1)).zeros z

private theorem rRest_count (R : BaseR) : Count (Rrest R) (rCount R) := by
  induction R with
  | nil => exact black_count
  | cons a R ih =>
    cases a with
    | r1 z => exact ih.off.on.zeros z
    | r2 => exact ih.off.on.on
    | r3 => exact ih.off.on.on.on

private theorem l_repQ (n : Nat) (L : BaseL) : lCount (repQ n L) = 2*n + lCount L := by
  induction n with
  | zero => simp [repQ]
  | succ n ih => simp only [repQ,lCount,ih]; omega

private theorem l_revL (A : List Nat) (L : BaseL) :
    lCount (revL A L) = 2*A.sum+A.length+lCount L := by
  induction A generalizing L with
  | nil => simp [revL]
  | cons a A ih =>
    simp only [revL,ih,lCount,l_repQ,List.sum_cons,List.length_cons]
    omega

private theorem r_repP (n : Nat) (R : BaseR) : rCount (repP n R) = 3*n+rCount R := by
  induction n with
  | zero => simp [repP]
  | succ n ih => simp only [repP,rCount,ih]; omega

private theorem r_repCons (n : Nat) (R : BaseR) :
    rCount (repCons (.r1 3) n R) = n+rCount R := by
  induction n with
  | zero => simp [repCons]
  | succ n ih => simp only [repCons,rCount,ih]; omega

private theorem r_baseT (n : Nat) : rCount (baseT n) = tailOnes n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|k
    · rfl
    · rfl
    · rw [baseT,tailOnes,r_repCons]
      simp only [rCount,ih k (by omega)]
      omega

private theorem r_tailTk (k : Nat) : rCount (tailTk_m3 k)+3 = tailOnes (k+2) := by
  have lo := fibB_ge_three (k+2) (by omega)
  rw [tailTk_m3,r_repCons,tailOnes]
  simp only [rCount,r_baseT]
  omega

/-- Both of the final transitions write a one. The new head cell is blank. -/
private theorem final_two_scored (L : BaseL) (R : BaseR) :
    ∃ d, ReachesIn tm 2 (baseEncode (.sARA,(0,1)::L,R)) d ∧ d.q = .Z ∧
      HasScore d (3 + rCount R + lCount L) := by
  refine ⟨⟨.Z,false,push true (push true (push false (push true (Rword R)))),Lword L⟩,
    rfl,rfl,?_⟩
  obtain ⟨a,hl⟩ := (rRest_count R).off.on.off.on.on
  obtain ⟨b,hr⟩ := lWord_count L
  refine ⟨a+b,?_⟩
  intro n hn
  obtain ⟨lx,lo⟩ := hl n (by omega)
  obtain ⟨rx,ro⟩ := hr n (by omega)
  refine ⟨?_,lo,ro⟩
  change marks (push true (push true (push false (push true (Rword R))))) n +
    0 + marks (Lword L) n = _
  unfold Rword
  rw [lx,rx]
  omega

private theorem tally (k v : Nat) (Q : List Nat) (lo : 2*fibB (k+4) ≤ v) :
    3 + rCount (repP (2*fibB (k+4)) (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k))) +
    lCount (repQ (v-fibB (k+4)+1-fibB (k+4)-1)
      (revL (twoList k v Q) ((2,0) :: repQ ((twoList k v Q).sum + (v-fibB (k+4)+1)-2) []))) =
      queueScore ⟨k+2,v::Q,1⟩ := by
  have he : fibB (k+4) = fibB (k+3) + fibB (k+2) + 2 := rfl
  have sum : (twoList k v Q).sum + v + fibB (k+2) + 1 = 4*(v+Q.sum) := by
    simp only [twoList,oneList,enter2,enter1,List.sum_cons,revTotal]
    omega
  have len : (twoList k v Q).length = Q.length+2 := by
    simp only [twoList,oneList,List.length_cons,List.length_reverse]
  have tau := r_tailTk k
  simp only [r_repP,rCount,l_repQ,l_revL,lCount,queueScore,List.sum_cons,List.length_cons]
  omega

theorem gate_raw_scored (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : 2*fibB (k+4) ≤ v) :
    ∃ d n, 1 ≤ n ∧ ReachesIn tm n (baseEncode (sPoint (k+2) (Q.reverse ++ [v]) 1)) d
      ∧ d.q = .Z ∧ HasScore d (queueScore ⟨k+2,v::Q,1⟩) := by
  have h := fibB_pos (k+4) (by omega)
  have h1 := to_second k v Q hQ (by omega)
  have h2 := bounce_M2_halt_gt k (twoList k v Q) (second_good k v Q hQ (by omega))
    (v-fibB (k+4)+1) (by omega)
  obtain ⟨n,_,r⟩ := h1.trans h2
  obtain ⟨d,s,hd,score⟩ := final_two_scored
    (repQ (v-fibB (k+4)+1 - fibB (k+4) - 1)
      (revL (twoList k v Q) ((2,0) :: repQ ((twoList k v Q).sum + (v-fibB (k+4)+1) - 2) [])))
    (repP (2*fibB (k+4)) (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k)))
  rw [tally k v Q lo] at score
  exact ⟨d,n+2,by omega,r.trans s,hd,score⟩

theorem Gate.raw_scored {s : Queue} (gate : Gate s) (valid : Valid s) :
    ∃ d n, 1 ≤ n ∧ ReachesIn tm n (queueEncode s) d ∧ d.q = .Z ∧
      HasScore d (queueScore s) := by
  rcases s with ⟨n,A,x⟩
  obtain ⟨v,Q,he,hn,hv⟩ := gate
  change 3 ≤ n at hn
  change 2*fibB (n+2) ≤ v at hv
  change Queue.mk n A x = ⟨n,v::Q,1⟩ at he
  cases he
  have hp := valid.2.2.2.2
  change ∀ z ∈ v :: Q, 1 ≤ z at hp
  have hQ := revPositive Q (by intro z hz; exact hp z (by simp [hz]))
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  simp only [queueEncode,queueBase,List.reverse_cons]
  exact gate_raw_scored k v Q hQ hv

theorem from_queue_scored {s : Queue} {E : List Nat} (w : Writes seed E s) (gate : Gate s) :
    ∃ n d, 53561 < n ∧ FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧
      HasScore d (queueScore s) := by
  obtain ⟨t,h⟩ := w.raw valid_seed
  obtain ⟨d,m,hm,r,hd,sc⟩ := gate.raw_scored (w.valid valid_seed)
  have raw := seeded.trans (h.trans r)
  exact ⟨53561+(t+m),d,by omega,⟨⟨d,raw,hd⟩,raw.exact⟩,raw,hd,sc⟩

theorem score_of_halt {s : Queue} {E : List Nat} (w : Writes seed E s) (gate : Gate s)
    {n : Nat} {d : Conf} (reach : ReachesIn tm n blank d) (stop : d.q = .Z) :
    HasScore d (queueScore s) := by
  obtain ⟨m,e,_,_,runE,he,score⟩ := from_queue_scored w gate
  have time : n=m := by
    by_cases lt : n<m
    · exact False.elim (runE.exact n lt d reach stop)
    by_cases gt : m<n
    · exact False.elim (reach.exact m gt e runE he)
    omega
  subst m
  unfold ReachesIn at reach runE
  rw [Option.some.inj (reach.symm.trans runE)]
  exact score

#print axioms from_queue_scored
#print axioms score_of_halt

end Bell295
