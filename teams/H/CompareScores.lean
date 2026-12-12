import Witness
import HydraBand

/- A check relating the two literal machines. If Antihydra ever matched
   the witness in time, it would strictly beat its score even writing 0.
   The time and score are conditional on a first halt. Its existence remains open. -/
namespace Audit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace H

/-- Exact population recovered from the hypothetical time and the final
    write, using any candidate r satisfying the integer square root test. -/
theorem recover (w : Bool) (d : Move) (t score r : Nat)
    (p : First (hydra w d) t) (sc : Score (run (hydra w d) t blank) score)
    (lo : r*r ≤ 60*t+169) (hi : 60*t+169 < (r+1)*(r+1)) :
    score + (1-w.toNat) = (r-13)/6 := by
  obtain ⟨s,eq,a,b⟩ := adjusted w d t score p sc
  have k : (6*s+13)*(6*s+13) ≤ 60*t+169 ∧ 60*t+169 < (6*s+15)*(6*s+15) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm s 6,
      Nat.mul_comm s 13,Nat.mul_comm s 15]
    omega
  have l : ¬r+1 ≤ 6*s+13 := fun f =>
    Nat.not_le_of_lt hi (Nat.le_trans (Nat.mul_le_mul f f) k.1)
  have u : ¬6*s+15 ≤ r := fun f =>
    Nat.not_le_of_lt k.2 (Nat.le_trans (Nat.mul_le_mul f f) lo)
  omega
end H

namespace Window

theorem large_g {b : Nat} (h : 63 ≤ b) : 64*b ≤ g b := by
  induction h with
  | refl => decide
  | @step b k ih =>
    have kb : 63 ≤ b := k
    unfold g at *
    rw [Nat.pow_succ]
    omega

theorem bound_seq (L n h b : Nat) (l : L ≤ b) (u : h ≤ b) (lo : 63 ≤ b) :
    let s := sequence (n+1) h b
    63 ≤ s.b ∧ 10*(L+s.h/3+17) ≤ s.b ∧ 6*(s.b*s.b) ≤ s.t := by
  induction n generalizing h b with
  | zero =>
    have e := large_g lo
    dsimp only [sequence,burn,bill]
    simp only [Nat.mul_add,Nat.mul_assoc]
    omega
  | succ n ih =>
    have e := large_g lo
    obtain ⟨u1,u2,u3⟩ := ih (h+3*b+5) (g b) (by omega) (by omega) (by omega)
    dsimp only [sequence]
    exact ⟨u1,u2,Nat.le_trans u3 (Nat.le_add_left _ _)⟩

structure Good (a : Seed) : Prop where
  length : a.w.length ≤ g a.x
  head : 3*a.x+2 ≤ g a.x
  large : 63 ≤ g a.x
  count : 0 < num a.w

theorem Good.summary {a : Seed} (h : Good a) :
    63 ≤ a.s.b ∧ 10*(a.w.length+a.q+17) ≤ a.s.b ∧ 6*(a.s.b*a.s.b) ≤ a.s.t := by
  have p := h.count
  obtain ⟨n,e⟩ : ∃ n, num a.w=n+1 := ⟨num a.w-1,by omega⟩
  unfold Seed.q Seed.s
  rw [e]
  exact bound_seq _ _ _ _ h.length h.head h.large

theorem Good.reset {a : Seed} (h : Good a) : Good a.next := by
  obtain ⟨lo,u,_⟩ := h.summary
  have p := large_g lo
  obtain ⟨q,e,_⟩ := fresh_info a.w.length a.q
  have b : 2^2 ≤ 2^(a.w.length+2) := Nat.pow_le_pow_right (by decide) (by omega)
  have v : 0 < 2^a.q := Nat.pow_pos (by decide)
  have t := Nat.mul_le_mul (show 1 ≤ 2^a.q by omega) (show 3 ≤ 2^(a.w.length+2)-1 by omega)
  unfold Seed.next
  constructor <;> dsimp only <;> omega

theorem lower_time (a : Seed) (u : Good a) (t : Nat) (h : a.stop ≤ t) :
    3*((a.score+1)*(a.score+1))+15*(a.score+1) < 5*t := by
  obtain ⟨lo,s,b⟩ := u.summary
  have n : 10*(a.score+1) ≤ 31*a.s.b := by unfold Seed.score; omega
  have q := Nat.mul_le_mul n n
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 31] at q
  have d := Nat.mul_le_mul_right a.s.b lo
  unfold Seed.stop Seed.work at h
  omega

theorem witness_separation :
    3*((Total+1)*(Total+1))+15*(Total+1) < 5*Tally := by
  have i : Good seed := by constructor <;> decide
  have last {x a b : Nat} (h : x ≤ b) : x ≤ a + b := Nat.le_trans h (Nat.le_add_left b a)
  exact lower_time third i.reset.reset Tally (last (Nat.le_refl _))

theorem compare {t u c s v : Nat}
    (gt : 3*((c+1)*(c+1))+15*(c+1) < 5*t)
    (le : t ≤ u) (hv : v ≤ s+1) (lt : 5*u < 3*(v*v)+15*v) : c < s := by
  by_cases h : v ≤ c+1
  · have a := Nat.mul_le_mul h h
    omega
  · omega

theorem comparison (w : Bool) (d : Move) (t score : Nat)
    (p : First (hydra w d) t) (sc : Score (run (hydra w d) t blank) score)
    (le : Tally ≤ t) : Total < score := by
  obtain ⟨v,h,_,u⟩ := H.adjusted w d t score p sc
  have a : v ≤ score+1 := by omega
  exact compare witness_separation le a u

#print axioms H.recover
#print axioms comparison
end Window
end Audit
