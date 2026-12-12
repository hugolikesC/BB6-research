import score.Envelope295
import writer.Interface

/-!
Sum the original values of a consumed prefix. The multiplier intervals
telescope exactly, even across a boundary in the middle of a row.
-/
namespace Bell295
open Writer
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Step.emission_bound {s t : Queue} {E : List Nat} (h : Step s E t) :
    1 ≤ E.length ∧ E.sum ≤ t.Q.sum := by
  cases h <;> simp only [raw_sum_append,List.sum_cons,List.length_cons,List.length_nil] <;>
    omega

theorem Writes.sum_monotone {s t : Queue} {E : List Nat} (w : Writes s E t) :
    s.Q.sum ≤ t.Q.sum := by
  obtain ⟨_,weight⟩ := w.weighted
  obtain ⟨_,_,d,_,lower⟩ := weight.envelope
  have positive : 1 ≤ (2:Nat)^d := Nat.pow_pos (by decide)
  have le := Nat.mul_le_mul_left s.Q.sum positive
  rw [Nat.mul_one] at le
  exact Nat.le_trans le lower

theorem Writes.emission_bound {s t : Queue} {E : List Nat} (w : Writes s E t) :
    E.sum ≤ E.length * t.Q.sum := by
  induction w with
  | done => simp
  | @next s u t a b head tail ih =>
    have bound := head.emission_bound
    have mono := tail.sum_monotone
    have one := Nat.mul_le_mul_right t.Q.sum bound.1
    rw [Nat.one_mul] at one
    rw [raw_sum_append,List.length_append,Nat.add_mul]
    omega

private theorem contribution (q b e : Nat) :
    q*2^e + (2^b-1)*(q*2^e) = q*2^(e+b) := by
  have p : 0 < (2:Nat)^b := Nat.pow_pos (by decide)
  have k : ((2:Nat)^b-1).succ=2^b := by omega
  rw [Nat.add_comm,← Nat.succ_mul,k,
      Nat.mul_comm (2^b),Nat.mul_assoc,Nat.pow_add]

theorem Writer.Matches.total_bounds {q margin e f : Nat} {ms : List Mark} {vs : List Nat}
    (h : Matches q margin e ms vs f) :
    (q-margin)*2^f ≤ (q-margin)*2^e + vs.sum ∧
    (q+margin)*2^e + vs.sum ≤ (q+margin)*2^f := by
  induction h with
  | nil => simp
  | @cons e f m v ms vs cover _ ih =>
    have low := cover.2.1
    have high := cover.2.2
    have a := contribution (q-margin) m.bits e
    have b := contribution (q+margin) m.bits e
    rw [List.sum_cons]
    omega

theorem Writer.Matches.cut {q margin e f : Nat} {ms : List Mark} {left right : List Nat}
    (h : Matches q margin e ms (left ++ right) f) :
    ∃ k a b, ms = a ++ b ∧ Matches q margin e a left k ∧ Matches q margin k b right f := by
  induction left generalizing e ms with
  | nil => exact ⟨e,[],ms,rfl,.nil e,h⟩
  | cons v left ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ m _ ms _ cover rest =>
      obtain ⟨k,a,b,eq,ha,hb⟩ := ih rest
      exact ⟨k,m::a,b,by rw [eq,List.cons_append],.cons cover ha,hb⟩

theorem prefix_bound {origin anchor : Queue} {warm vs : List Nat} {ms : List Mark}
    {q margin e : Nat} (written : Writes origin warm anchor) (base : anchor.Q.sum=q)
    (prefix_match : Matches q margin 0 ms vs e) (thin : 2000*margin ≤ q)
    (long : 2000*(warm.length+1) ≤ 2^e) :
    999*(q*2^e) ≤ 1000*(origin.Q ++ warm ++ vs).sum ∧
    1000*(origin.Q ++ warm ++ vs).sum ≤ 1001*(q*2^e) := by
  have initial := written.sum_monotone
  have earlier := written.emission_bound
  rw [base] at initial earlier
  have err := Nat.mul_le_mul_right (2^e) thin
  rw [Nat.mul_assoc] at err
  have prior := Nat.mul_le_mul_right q long
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^e) q] at prior
  have total := prefix_match.total_bounds
  simp only [Nat.pow_zero,Nat.mul_one,Nat.sub_mul,Nat.add_mul] at total
  rw [raw_sum_append,raw_sum_append]
  omega

theorem scaled_anchor {q r a b : Nat} (low : a*2^r ≤ 1000*q)
    (high : 1000*q ≤ b*2^r) (e : Nat) :
    a*2^(e+r) ≤ 1000*(q*2^e) ∧ 1000*(q*2^e) ≤ b*2^(e+r) := by
  rw [Nat.add_comm e r,Nat.pow_add]
  simp only [← Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_right _ low,Nat.mul_le_mul_right _ high⟩

#print axioms prefix_bound
end Bell295
