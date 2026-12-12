import score.Score295
import reader.Read295

/-!
Coarse lower bounds that use only the total number of emissions already
certified. These proofs do not require individual move counts for the rows.
-/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The oldest entry is at most half the total sum. -/
def Balanced : List Nat → Prop
  | [] => False
  | v::Q => v ≤ Q.sum

private inductive Grows (a b : Nat) : Nat → Prop
  | one (bound : 3*a ≤ 2*b) : Grows a b 1
  | two (bound : 2*a ≤ b) : Grows a b 2
  | four (bound : 4*a ≤ b) : Grows a b 4

private theorem Step.growth {s t : Queue} {E : List Nat}
    (step : Step s E t) (vld : Valid s) (bal : Balanced s.Q) :
    Balanced t.Q ∧ Grows s.Q.sum t.Q.sum E.length := by
  cases step with
  | up n x Q hn hx =>
    cases Q with
    | nil => exact False.elim bal
    | cons v Q =>
      simp only [Balanced,List.cons_append,List.sum_cons,raw_sum_append,List.sum_nil,upV]
        at bal ⊢
      exact ⟨by omega,.one (by omega)⟩
  | take n v Q hn =>
    cases Q with
    | nil =>
      have len := vld.2.2.2.1
      change 4 ≤ 1 at len
      omega
    | cons w Q =>
      simp only [Balanced,List.cons_append,List.sum_cons,raw_sum_append,List.sum_nil,takeV]
        at bal ⊢
      exact ⟨by omega,.one (by omega)⟩
  | pair n x Q hn lo hi =>
    cases Q with
    | nil => exact False.elim bal
    | cons v Q =>
      simp only [Balanced,List.cons_append,List.sum_cons,raw_sum_append,List.sum_nil,pair1]
        at bal ⊢
      exact ⟨by omega,.two (by omega)⟩
  | small n v Q hn hv =>
    have b := B_lower n
    simp only [Balanced,List.sum_cons,raw_sum_append,List.sum_nil,small1] at bal ⊢
    exact ⟨by omega,.two (by omega)⟩
  | mid n v Q hn lo hi =>
    have b := B_lower (n+1)
    simp only [Balanced,List.sum_cons,raw_sum_append,List.sum_nil,exit1,enter1] at bal ⊢
    exact ⟨by omega,.two (by omega)⟩
  | large n v Q hn lo hi =>
    have b := B_lower n
    simp only [Balanced,List.sum_cons,raw_sum_append,List.sum_nil,exit2,enter1] at bal ⊢
    exact ⟨by omega,.four (by omega)⟩

-- The factor of three accounts for a single unpaired emission.
private def scaled (n q : Nat) := (if n%2=0 then 2*q else 3*q) * 2^(n/2)

private theorem Grows.scaled_le {a b k : Nat} (g : Grows a b k) (m : Nat) :
    scaled (k+m) a ≤ scaled m b := by
  unfold scaled
  cases g with
  | one h =>
    by_cases e : m%2=0
    · rw [if_neg (show ¬ (1+m)%2=0 by omega), if_pos e,
          show (1+m)/2=m/2 by omega]
      exact Nat.mul_le_mul_right _ h
    · rw [if_pos (show (1+m)%2=0 by omega), if_neg e,
          show (1+m)/2=m/2+1 by omega,Nat.pow_succ,
          Nat.mul_comm (2^(m/2)) 2,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  | two h =>
    rw [show (2+m)%2=m%2 by omega,show (2+m)/2=m/2+1 by omega,Nat.pow_succ,
        Nat.mul_comm (2^(m/2)) 2,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by split <;> omega)
  | four h =>
    rw [show (4+m)%2=m%2 by omega,show (4+m)/2=m/2+2 by omega,Nat.pow_add,
        show (2:Nat)^2=4 by decide,Nat.mul_comm (2^(m/2)) 4,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by split <;> omega)

theorem Writes.expands {s t : Queue} {E : List Nat}
    (trace : Writes s E t) (vld : Valid s) (bal : Balanced s.Q) :
    s.Q.sum * 2^(E.length/2) ≤ t.Q.sum := by
  have grow : scaled E.length s.Q.sum ≤ 2*t.Q.sum := by
    induction trace with
    | done => simp [scaled]
    | next step _ ih =>
      have ⟨b,g⟩ := step.growth vld bal
      rw [List.length_append]
      exact Nat.le_trans (g.scaled_le _) (ih (step.valid vld) b)
  have lower : 2*(s.Q.sum * 2^(E.length/2)) ≤ scaled E.length s.Q.sum := by
    unfold scaled
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by split <;> omega)
  omega

theorem Gate.score_lower {s : Queue} (g : Gate s) :
    14*s.Q.sum + s.Q.length + 17 + tailOnes s.n ≤ queueScore s := by
  have eq := g.score_balance
  rcases s with ⟨n,A,x⟩
  obtain ⟨v,Q,he,_,hv⟩ := g
  change 2*fibB (n+2) ≤ v at hv
  change Queue.mk n A x = ⟨n,v::Q,1⟩ at he
  cases he
  have le : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
  simp only [List.sum_cons,List.length_cons] at eq ⊢
  omega

/-- Total marks from the seed. The bound remains true after any further
writer rows that follow the certified prefix. -/
theorem score_exponential {s : Queue} {E F : List Nat}
    (trace : Writes seed (E ++ F) s) (gate : Gate s) :
    644 * 2^(E.length/2) ≤ queueScore s := by
  have growth := trace.expands valid_seed
    (show Balanced seed.Q by change 4 ≤ [4,12,26].sum; decide)
  change 46 * 2^((E ++ F).length/2) ≤ s.Q.sum at growth
  rw [List.length_append] at growth
  have p : 2^(E.length/2) ≤ (2:Nat)^((E.length+F.length)/2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have bound := gate.score_lower
  omega

def window (c : Conf) (m : Nat) := marks c.left m + bitMark c.here + marks c.right m

private theorem marks_step (xs : Bits) (m : Nat) : marks xs m ≤ marks xs (m+1) := by
  induction m generalizing xs with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h := ih (drop1 xs)
    change bitMark (xs 0) + marks (drop1 xs) m ≤
      bitMark (xs 0) + marks (drop1 xs) (m+1)
    omega

private theorem mark_bound (w : Bool) : bitMark w ≤ 1 := by
  cases w <;> decide

private theorem left_window (c : Conf) (q : State) (w : Bool) (m : Nat) :
    window ⟨q,c.left 0,drop1 c.left,push w c.right⟩ m ≤ window c (m+1)+1 := by
  cases m with
  | zero =>
    change 0 + bitMark (c.left 0) + 0 ≤ _
    have := mark_bound (c.left 0)
    omega
  | succ m =>
    have h := mark_bound w
    have le := Nat.le_trans (marks_step c.right m) (marks_step c.right (m+1))
    change marks (drop1 c.left) (m+1) + bitMark (c.left 0) +
      (bitMark w + marks c.right m) ≤
      (bitMark (c.left 0) + marks (drop1 c.left) (m+1)) +
        bitMark c.here + marks c.right (m+1+1) + 1
    omega

private theorem right_window (c : Conf) (q : State) (w : Bool) (m : Nat) :
    window ⟨q,c.right 0,push w c.left,drop1 c.right⟩ m ≤ window c (m+1)+1 := by
  cases m with
  | zero =>
    change 0 + bitMark (c.right 0) + 0 ≤ _
    have := mark_bound (c.right 0)
    omega
  | succ m =>
    have h := mark_bound w
    have le := Nat.le_trans (marks_step c.left m) (marks_step c.left (m+1))
    change bitMark w + marks c.left m + bitMark (c.right 0) +
      marks (drop1 c.right) (m+1) ≤ marks c.left (m+1+1) +
        bitMark c.here + (bitMark (c.right 0) + marks (drop1 c.right) (m+1)) + 1
    omega

private theorem window_step {c d : Conf} (h : tm c = some d) (m : Nat) :
    window d m ≤ window c (m+1)+1 := by
  unfold tm at h
  cases he : table c.q c.here with
  | none => simp [he] at h
  | some cmd =>
    obtain ⟨w,dir,q⟩ := cmd
    cases dir with
    | L =>
      simp only [he,Option.some.injEq] at h
      subst d
      exact left_window c q w m
    | R =>
      simp only [he,Option.some.injEq] at h
      subst d
      exact right_window c q w m

theorem ReachesIn.window_le {c d : Conf} {n : Nat} (h : ReachesIn tm n c d)
    (m : Nat) : window d m ≤ window c (m+n)+n := by
  induction n generalizing c with
  | zero =>
    change some c = some d at h
    cases h
    exact Nat.le_refl _
  | succ n ih =>
    unfold ReachesIn at h
    rw [run] at h
    cases ht : tm c with
    | none => rw [ht] at h; contradiction
    | some e =>
      rw [ht] at h
      have rest := ih (c:=e) h
      have step := window_step ht (m+n)
      rw [show m+n.succ=m+n+1 by omega]
      omega

theorem HasScore.le_steps {d : Conf} {n k : Nat} (sc : HasScore d k)
    (reach : ReachesIn tm n blank d) : k ≤ n := by
  have empty (m : Nat) : marks black m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change 0 + marks black m = 0
      rw [ih,Nat.zero_add]
  obtain ⟨r,h⟩ := sc
  have eq : window d r = k := (h r (by omega)).1
  have off : window blank (r+n) = 0 := by
    change marks black (r+n) + 0 + marks black (r+n) = 0
    rw [empty]
  have up := reach.window_le r
  rw [eq,off,Nat.zero_add] at up
  exact up

theorem reader_large {E : List Nat} {S : Queue} (writer : Writes seed E S)
    (reader : ReadCert 2 0 ([4,4,12,26] ++ E)) :
    ∃ n d k, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧ HasScore d k ∧
      644 * 2^(E.length/2) ≤ k ∧ k ≤ n := by
  obtain ⟨F,u,trace,gate⟩ := reader_to_gate_full writer reader
  obtain ⟨n,d,_,first,raw,hd,sc⟩ := from_queue_scored trace gate
  exact ⟨n,d,queueScore u,first,raw,hd,sc,score_exponential trace gate,sc.le_steps raw⟩

#print axioms reader_large

end Bell295
