import gscore.SumPlan

/-!
Every sufficiently high register below the next take or overshoot must
come from a long run of pairs. The relevant bound concerns only the
original entries removed before the gate. Their later increments are
charged to the nondecreasing credit already used in the group ledger.
-/
namespace Bell295.ExactSum
open Writer
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Ignore a suffix of length k. The preceding entries are at most P. -/
def Earlier (k P : Nat) : List Nat → Prop
| [] => True
| v::Q => (k ≤ Q.length → v ≤ P) ∧ Earlier k P Q

theorem earlier_mono {k p q : Nat} {X : List Nat} (h : Earlier k p X) (le : p ≤ q) :
    Earlier k q X := by
  induction X with
  | nil => trivial
  | cons v X ih =>
    rw [Earlier] at h ⊢
    exact ⟨fun g => Nat.le_trans (h.1 g) le,ih h.2⟩

theorem earlier_suffix {k P : Nat} {Q : List Nat} (short : Q.length ≤ k) :
    Earlier k P Q := by
  induction Q with
  | nil => trivial
  | cons v Q ih =>
    rw [List.length_cons] at short
    exact And.intro (fun h => by omega) (ih (by omega))

theorem earlier_history {P : Nat} {X : List Nat} (Y : List Nat)
    (bound : ∀ v ∈ X, v ≤ P) : Earlier Y.length P (X++Y) := by
  induction X with
  | nil => exact earlier_suffix (Nat.le_refl _)
  | cons x X ih =>
    rw [List.cons_append,Earlier]
    exact ⟨fun _ => bound x (by simp),ih (fun v hv => bound v (by simp [hv]))⟩

theorem earlier_raise {k P Q v : Nat} {X : List Nat}
    (h : Earlier k P (v::X)) (higher : P+1 ≤ Q) : Earlier k Q ((v+1)::X) := by
  rw [Earlier] at h ⊢
  exact ⟨fun g => by have := h.1 g; omega,earlier_mono h.2 (by omega)⟩

private theorem room {s t : Queue} {E : List Nat} (h : Writes s E t) :
    t.Q.length ≤ (s.Q ++ E).length := by
  induction h with
  | done => simp
  | next step _ ih =>
    cases step <;> simp only [List.length_append,List.length_cons,List.length_nil] at * <;> omega

def divisibleAt (s : Queue) (k : Nat) :=
  2^(3*k) ∣ 49*s.Q.sum + fee (fibB (s.n-1)) (fibB s.n) s.x

def residueAt (s : Queue) (k : Nat) :=
  ∃ z, 49*s.Q.sum + 21*fibB (s.n-1) + 14*fibB (s.n-2) = 9 + 2^(3*k)*z

structure Stable (s : Queue) (P : Nat) : Prop where
  upper : s.x ≤ fibB s.n + P + credit s + 3
  pairs : ∀ k, s.x ≤ fibB s.n+2 → P+credit s+4+2*k ≤ s.x → divisibleAt s k
  last : s.x = 1 → ∀ k, P+credit s+4+2*k ≤ fibB (s.n-1)+2 → residueAt s k

private theorem short_register (s : Queue) (P : Nat)
    (lo : 2 ≤ s.x) (hi : s.x ≤ 4) (h : 1 ≤ s.n) : Stable s P := by
  have cr : 1 ≤ credit s := by unfold credit; omega
  exact ⟨by omega,by intro k _ _; omega,by intro e; omega⟩

private theorem next_up {n x P : Nat} {Q : List Nat}
    (a : Stable ⟨n,Q,x⟩ P) (hx : fibB n+2 ≤ x) :
    Stable ⟨n+1,Q++[upV Q x],x-fibB n-1⟩ P := by
  have old := a.upper
  simp only [credit] at old
  constructor
  · simp only [credit]; omega
  · intro k _ lo
    simp only [credit] at lo
    omega
  · intro one k lim
    change x-fibB n-1 = 1 at one
    have eq : x = fibB n+2 := by omega
    simp only [credit,Nat.add_sub_cancel] at lim
    obtain ⟨y,div⟩ := a.pairs k (by exact Nat.le_of_eq eq) (by simp only [credit]; omega)
    change 49*Q.sum + fee (fibB (n-1)) (fibB n) x = 2^(3*k)*y at div
    refine ⟨2*y,?_⟩
    simp only [raw_sum_append,List.sum_cons,List.sum_nil,upV,Nat.add_sub_cancel,
      show n+1-2=n-1 by omega]
    rw [Nat.mul_left_comm _ 2]
    unfold fee at div
    omega

private theorem next_pair {n x P : Nat} {Q : List Nat}
    (a : Stable ⟨n,Q,x⟩ P) (lo : 2 ≤ x) (hi : x ≤ fibB n) :
    Stable ⟨n,Q++PairWord n x Q,x+2⟩ P := by
  constructor
  · simp only [credit]; omega
  · intro k _ big
    cases k with
    | zero =>
      unfold divisibleAt
      simp
    | succ k =>
      simp only [credit] at big
      obtain ⟨y,e⟩ := a.pairs k (by change x ≤ fibB n + 2; omega) (by simp only [credit]; omega)
      change 49*Q.sum + fee (fibB (n-1)) (fibB n) x = 2^(3*k)*y at e
      refine ⟨y,?_⟩
      change 49*(Q++PairWord n x Q).sum + fee (fibB (n-1)) (fibB n) (x+2) = _
      rw [show 3*(k+1)=3+3*k by omega,Nat.pow_add,Nat.mul_assoc,← e]
      simp only [PairWord,raw_sum_append,List.sum_cons,List.sum_nil,pair2,pair1,fee]
      omega
  · intro h
    change x+2 = 1 at h
    omega

private theorem advance {s u : Queue} {E F : List Nat} {k P : Nat}
    (a : Stable s P) (step : Step s E u)
    (prior : Earlier k (P+credit s) (s.Q++(E++F)))
    (remaining : k ≤ (u.Q++F).length) :
    Stable u P ∧ Earlier k (P+credit u) (u.Q++F) := by
  cases step with
  | up n x Q hn hx =>
    simp only [List.append_assoc] at prior ⊢
    exact ⟨next_up a hx,earlier_mono prior (by simp only [credit]; omega)⟩
  | take n v Q hn =>
    simp only [List.append_assoc,List.cons_append] at prior remaining ⊢
    rw [Earlier] at prior
    have vbound := prior.1 remaining
    have b := B_lower n
    refine ⟨⟨?_,?_,?_⟩,earlier_mono prior.2 (by simp only [credit]; omega)⟩
    · simp only [credit] at vbound ⊢
      omega
    · intro i small
      change v+fibB n+3 ≤ fibB n+2 at small
      omega
    · intro h
      change v+fibB n+3=1 at h
      omega
  | pair n x Q hn lo hi =>
    simp only [List.append_assoc] at prior ⊢
    exact ⟨next_pair a lo hi,earlier_mono prior (by simp only [credit]; omega)⟩
  | small n v Q hn hv =>
    simp only [List.append_assoc,List.cons_append] at prior ⊢
    exact ⟨short_register _ _ (by simp) (by simp) (show 1≤n by omega),
      earlier_raise prior (by simp only [credit]; omega)⟩
  | mid n v Q hn lo hi =>
    simp only [List.append_assoc,List.cons_append] at prior ⊢
    exact ⟨short_register _ _ (by simp) (by simp) (show 1≤n by omega),
      earlier_raise prior (by simp only [credit]; omega)⟩
  | large n v Q hn lo hi =>
    simp only [List.append_assoc,List.cons_append] at prior ⊢
    exact ⟨short_register _ _ (by simp) (by simp) (show 1≤n by omega),
      earlier_raise prior (by simp only [credit]; omega)⟩

theorem stable_of_writes {s t : Queue} {E : List Nat} {P : Nat}
    (path : Writes s E t) (a : Stable s P)
    (prior : Earlier t.Q.length (P+credit s) (s.Q++E)) : Stable t P := by
  induction path with
  | done => exact a
  | next head tail ih =>
    have h := advance a head prior (room tail)
    exact ih h.1 h.2

theorem final_residue {s : Queue} {E past : List Nat} {P k : Nat}
    (path : Writes seed E s) (gate : Gate s)
    (hist : seed.Q ++ E = past ++ s.Q)
    (bound : ∀ v ∈ past, v ≤ P)
    (gap : P+s.n+4+2*k ≤ fibB (s.n-1)+2) : residueAt s k := by
  have prior : Earlier s.Q.length (P+credit seed) (seed.Q++E) := by
    rw [hist]
    exact earlier_mono (earlier_history _ bound) (Nat.le_add_right _ _)
  have st := stable_of_writes path (short_register _ _ (by decide) (by decide) (by decide)) prior
  obtain ⟨_,_,eq,_,_⟩ := gate
  have one : s.x = 1 := congrArg Queue.x eq
  exact st.last one k (by simpa [credit,one] using gap)

#print axioms final_residue
end Bell295.ExactSum
