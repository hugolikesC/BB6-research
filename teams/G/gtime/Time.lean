import gtime.Charges
import score.Prefix295

/-!
The row clock acts only on the queue, and composes exact raw paths
through the same seed and gate as the independent halting proof.
The transfer structure follows the group's Transfer295.lean.
-/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

private theorem positive {n x v : Nat} {Q : List Nat}
    (h : Valid ⟨n,v::Q,x⟩) : 1 ≤ v ∧ AllPos Q.reverse := by
  obtain ⟨_,_,_,_,hp⟩ := h
  change ∀ z ∈ v :: Q, 1 ≤ z at hp
  exact ⟨hp v (by simp),revPositive Q (by intro z hz; exact hp z (by simp [hz]))⟩

theorem at_test (k v : Nat) (Q : List Nat) :
    row ⟨k+2,v::Q,1⟩ = zeroRow k v Q := by
  have big := fibB_ge_three (k+2) (by omega)
  simp only [row,Nat.add_sub_cancel]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem step_time {s t : Queue} {E : List Nat} (h : Step s E t) (valid : Valid s) :
    ∃ n, row s = (n,some t) ∧ ReachesIn tm n (queueEncode s) (queueEncode t) := by
  cases h with
  | up n x Q hn hx =>
    refine ⟨upFee n Q.reverse x,?_,?_⟩
    · simp only [row,if_pos hx]
    · have r := (timed_up_raw n Q.reverse x hn (revPositive Q valid.2.2.2.2) hx).2
      rw [revTotal] at r
      simp only [queueEncode,queueBase,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.nil_append]
      exact r
  | take n v Q hn =>
    obtain ⟨hv,hQ⟩ := positive valid
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    refine ⟨takeFee k Q.reverse v,?_,?_⟩
    · simp only [row,Nat.add_sub_cancel]
      rw [if_neg (by omega),if_neg (by omega),if_pos trivial]
    · have r := (timed_hit_raw k Q.reverse v hQ hv).2
      simp only [raw_sum_append,revTotal,List.sum_cons,List.sum_nil,Nat.add_zero] at r
      rw [Nat.add_comm Q.sum v] at r
      simp only [queueEncode,queueBase,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.nil_append]
      exact r
  | pair n x Q hn lo hi =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    refine ⟨pairFee k x Q,?_,?_⟩
    · simp only [row,Nat.add_sub_cancel]
      rw [if_neg (by omega),if_pos ⟨lo,hi⟩]
    · simp only [queueEncode,queueBase,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.nil_append]
      exact (timed_pair_raw k x Q (revPositive Q valid.2.2.2.2) lo hi).2
  | small n v Q hn hi =>
    obtain ⟨hv,hQ⟩ := positive valid
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    refine ⟨smallFee k v Q,?_,?_⟩
    · rw [at_test]
      simp only [zeroRow,if_pos hi]
    · simp only [queueEncode,queueBase,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.nil_append]
      exact (timed_small_raw k v Q hQ hv hi).2
  | mid n v Q hn lo hi =>
    obtain ⟨_,hQ⟩ := positive valid
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    refine ⟨midFee k v Q,?_,?_⟩
    · rw [at_test]
      change v+2 ≤ fibB (k+4) at hi
      simp only [zeroRow]
      rw [if_neg (by omega),if_pos ⟨lo,hi⟩]
    · simp only [queueEncode,queueBase,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.nil_append]
      exact (timed_mid_raw k v Q hQ lo hi).2
  | large n v Q hn lo hi =>
    obtain ⟨_,hQ⟩ := positive valid
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    refine ⟨largeFee k v Q,?_,?_⟩
    · rw [at_test]
      change fibB (k+4)+1 ≤ v at lo
      change v+2 ≤ 2*fibB (k+4) at hi
      have greater : fibB (k+4) = fibB (k+3)+fibB (k+2)+2 := rfl
      simp only [zeroRow]
      rw [if_neg (by omega),if_neg (by omega),if_pos ⟨lo,hi⟩]
    · simp only [queueEncode,queueBase,List.reverse_append,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.nil_append]
      exact (timed_large_raw k v Q hQ lo hi).2

theorem gate_time {s : Queue} (gate : Gate s) (valid : Valid s) :
    ∃ n d, row s = (n,none) ∧ ReachesIn tm n (queueEncode s) d ∧ d.q = .Z := by
  rcases s with ⟨n,A,x⟩
  obtain ⟨v,Q,he,hn,hv⟩ := gate
  change 3 ≤ n at hn
  change 2*fibB (n+2) ≤ v at hv
  change Queue.mk n A x = ⟨n,v::Q,1⟩ at he
  cases he
  obtain ⟨_,hQ⟩ := positive valid
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  change 2*fibB (k+4) ≤ v at hv
  have greater : fibB (k+4) = fibB (k+3)+fibB (k+2)+2 := rfl
  obtain ⟨d,r,z⟩ := timed_gate_raw k v Q hQ hv
  refine ⟨gateFee k v Q,d,?_,?_,z⟩
  · rw [at_test]
    simp only [zeroRow]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hv]
  · simpa only [queueEncode,queueBase,List.reverse_cons] using r

theorem trace_time {s u : Queue} {E : List Nat} (w : Writes s E u) (v : Valid s)
    (g : Gate u) {k : Nat} (fuel : E.length ≤ k) :
    ∃ d, ReachesIn tm (elapsed k s) (queueEncode s) d ∧ d.q = .Z := by
  induction w generalizing k with
  | done s =>
    obtain ⟨t,d,h,r,z⟩ := gate_time g v
    cases k <;> simp only [elapsed,h] <;> exact ⟨d,r,z⟩
  | @next s u t A B step _ ih =>
    have positive_count := step.emission_bound.1
    rw [List.length_append] at fuel
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨m,h,r⟩ := step_time step v
      obtain ⟨d,p,z⟩ := ih (step.valid v) g (k:=k) (by omega)
      rw [elapsed,h]
      exact ⟨d,r.trans p,z⟩

theorem first_halt_at {s : Queue} {E : List Nat} (w : Writes seed E s) (g : Gate s)
    {k : Nat} (fuel : E.length ≤ k) : FirstHalt (53561 + elapsed k seed) := by
  obtain ⟨d,r,z⟩ := trace_time w valid_seed g fuel
  have p := seeded.trans r
  exact ⟨⟨d,p,z⟩,p.exact⟩

#print axioms step_time
#print axioms gate_time
#print axioms first_halt_at
end Bell295.Clock
