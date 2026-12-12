import gscore.Digits
import gscore.LowScore

/-!
The blank tape, raw score, exact bit length, length of the bit length,
3,048 leading bits and 3,072 low bits are all witnessed on a single run.
-/
namespace Check295.Exact
open Bell295 Bell295.Writer Bell295.Aging
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8192

def totalPower : Nat := powerAt hitLevel (hitIndex+4) originalTotal
def scoreBits : Nat := totalPower + 10

private theorem tower_bounds {z g k : Nat}
    (bits : IsLength z (g+10)) (scale : BinaryScale z (k+1))
    (low : g%2^3071 = powerLow) (large : 3071 ≤ k) :
    IsLength (g+10) (k+1) ∧ 2^(2^k) ≤ z ∧ z < 2^(2^(k+1)) := by
  obtain ⟨r,bs,sc⟩ := scale
  rw [← bits.unique bs] at sc
  refine ⟨sc,?_,?_⟩
  · have gt : 2^k < g+10 := by
      have le := sc.2.1
      rw [Nat.add_sub_cancel] at le
      have nz : (g+10)%2^3071 ≠ 0 := by
        rw [Nat.add_mod,low]
        decide +kernel
      have dv : (2:Nat)^3071 ∣ 2^k :=
        ⟨2^(k-3071),by rw [← Nat.pow_add,Nat.add_sub_of_le large]⟩
      have ne : 2^k ≠ g+10 := by
        intro eq
        rw [← eq,Nat.mod_eq_zero_of_dvd dv] at nz
        contradiction
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) bits.2.1
  · exact Nat.lt_of_lt_of_le bits.2.2 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt sc.2.2))

/-- An exact expression for the bit count uses 3,420 compressed packets,
the final two earlier entries, Fibonacci numbers and integer arithmetic. -/
structure ScoreFacts (z : Nat) : Prop where
  high : HasTop z scoreBits
  low : z % 2^3072 = scoreLow
  shift_low : totalPower % 2^3071 = powerLow
  scale : IsLength scoreBits (hitExponent+4605)
  lower : 2^(2^(hitExponent+4604)) ≤ z
  upper : z < 2^(2^(hitExponent+4605))

theorem Witness.score {s : Queue} {E past vs : List Nat} (h : Witness s E past vs) :
    ScoreFacts (queueScore s) := by
  have a := h.digits
  rw [h.total] at a
  have top : HasTop (queueScore s) scoreBits := a.2.1
  have g : totalPower % 2^3071 = powerLow := h.power_low a.1
  have ratio : Ratios295 s past (hitExponent+4603) (q*2^hitExponent) := by
    rw [h.prior]
    exact Scale295.ratios h.level h.marks
  have sc := scale295 h.written h.gate h.history ratio
    (show NearScore s (queueScore s) by unfold NearScore; omega)
  have bounds := tower_bounds (g:=totalPower) (k:=hitExponent+4604) top.1 sc g
    (by decide +kernel)
  exact ⟨top,h.score_low,g,bounds.1,bounds.2.1,bounds.2.2⟩

theorem scored295 :
    ∃ time tape z, 53561 < time ∧ FirstHalt time ∧ ReachesIn tm time blank tape ∧
      tape.q = .Z ∧ HasScore tape z ∧ z ≤ time ∧ ScoreFacts z := by
  obtain ⟨s,E,past,vs,h⟩ := witnessed
  obtain ⟨time,tape,gt,first,path,halt,score⟩ := from_queue_scored h.written h.gate
  exact ⟨time,tape,queueScore s,gt,first,path,halt,score,score.le_steps path,h.score⟩

#print axioms scored295
end Check295.Exact
