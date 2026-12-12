import Seed295
import Rows295
import reader.Valid295

/-!
The raw machine and the arithmetic trajectory meet here. A Writes proof
can contain any finite concatenation of the six rows, ending at Gate.
Every such proof starting at seed gives a concrete first halt.
-/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem front_ok {n x v : Nat} {Q : List Nat}
    (h : Valid ⟨n,v::Q,x⟩) : 1 ≤ v ∧ AllPos Q.reverse := by
  obtain ⟨_,_,_,_,hp⟩ := h
  change ∀ z ∈ v :: Q, 1 ≤ z at hp
  exact ⟨hp v (by simp),revPositive Q (by intro z hz; exact hp z (by simp [hz]))⟩

/-- A row from a valid state takes at least one literal step. -/
theorem Step.raw {s t : Queue} {E : List Nat} (h : Step s E t) (vld : Valid s) :
    ∃ n, 1 ≤ n ∧ ReachesIn tm n (queueEncode s) (queueEncode t) := by
  change BR 1 (queueBase s) (queueBase t)
  cases h with
  | up n x Q hn hx =>
    have r := up_raw n Q.reverse x hn (revPositive Q vld.2.2.2.2) hx
    rw [revTotal] at r
    simp only [queueBase, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.cons_append,List.nil_append]
    exact r
  | take n v Q hn =>
    obtain ⟨hv,hQ⟩ := front_ok vld
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    have r := hit_raw k Q.reverse v hQ hv
    simp only [raw_sum_append,revTotal,List.sum_cons,List.sum_nil,Nat.add_zero] at r
    rw [Nat.add_comm Q.sum v] at r
    simp only [queueBase, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.cons_append,List.nil_append]
    exact r
  | pair n x Q hn lo hi =>
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    simp only [queueBase, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.cons_append,List.nil_append]
    exact pair_raw k x Q (revPositive Q vld.2.2.2.2) lo hi
  | small n v Q hn hi =>
    obtain ⟨hv,hQ⟩ := front_ok vld
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    simp only [queueBase, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.cons_append,List.nil_append]
    exact small_raw k v Q hQ hv hi
  | mid n v Q hn lo hi =>
    obtain ⟨_,hQ⟩ := front_ok vld
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    simp only [queueBase, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.cons_append,List.nil_append]
    exact mid_raw k v Q hQ lo hi
  | large n v Q hn lo hi =>
    obtain ⟨_,hQ⟩ := front_ok vld
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    simp only [queueBase, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.cons_append,List.nil_append]
    exact large_raw k v Q hQ lo hi

theorem Writes.raw {s t : Queue} {E : List Nat} (w : Writes s E t) (vld : Valid s) :
    ∃ n, ReachesIn tm n (queueEncode s) (queueEncode t) := by
  induction w with
  | done s => exact ⟨0,ReachesIn.zero _ _⟩
  | next h _ ih =>
    obtain ⟨n,_,r⟩ := h.raw vld
    obtain ⟨m,r'⟩ := ih (h.valid vld)
    exact ⟨n+m,r.trans r'⟩

theorem Gate.raw {s : Queue} (h : Gate s) (vld : Valid s) :
    ∃ d n, 1 ≤ n ∧ ReachesIn tm n (queueEncode s) d ∧ d.q = .Z := by
  rcases s with ⟨n,A,x⟩
  obtain ⟨v,Q,he,hn,hv⟩ := h
  change 3 ≤ n at hn
  change 2*fibB (n+2) ≤ v at hv
  change Queue.mk n A x = ⟨n,v::Q,1⟩ at he
  cases he
  obtain ⟨_,hQ⟩ := front_ok vld
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  simp only [queueEncode,queueBase,List.reverse_cons]
  exact gate_raw k v Q hQ hv

/-- A blank first halt counts the unique transition entering Z. -/
def FirstHalt (n : Nat) : Prop :=
  (∃ d, ReachesIn tm n blank d ∧ d.q = .Z) ∧
  ∀ m : Nat, m < n → ∀ e, ReachesIn tm m blank e → e.q ≠ .Z

/-- The sole external premise is a finite witness in the explicit
oldest-first queue. The checked raw prefix itself has length 53,561. -/
theorem from_queue {s : Queue} {E : List Nat} (w : Writes seed E s) (g : Gate s) :
    ∃ n, 53561 < n ∧ FirstHalt n := by
  obtain ⟨t,h⟩ := w.raw valid_seed
  obtain ⟨d,m,hm,r,hd⟩ := g.raw (w.valid valid_seed)
  have raw := seeded.trans (h.trans r)
  exact ⟨53561+(t+m),by omega,⟨d,raw,hd⟩,raw.exact⟩

#print axioms Step.raw
#print axioms Gate.raw
#print axioms from_queue
end Bell295
