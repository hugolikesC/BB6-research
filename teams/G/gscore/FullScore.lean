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

private theorem aligned_bounds {z g r : Nat}
    (bits : IsLength z (g+10)) (scale : BinaryScale z (r+4605))
    (low : g%2^3071 = powerLow) :
    IsLength (g+10) (r+4605) ∧
      2^(2^(r+4604)) ≤ z ∧ z < 2^(2^(r+4605)) := by
  have h := tower_bounds (k:=r+4604) bits scale low (by omega)
  rw [show r+4604+1=r+4605 by omega] at h
  exact h

/-- An exact expression for the bit count uses 3,420 compressed packets,
the final two earlier entries, Fibonacci numbers and integer arithmetic. -/
structure ScoreData (z r g : Nat) : Prop where
  high : HasTop z (g+10)
  low : z % 2^3072 = scoreLow
  shift_low : g % 2^3071 = powerLow
  scale : IsLength (g+10) (r+4605)
  lower : 2^(2^(r+4604)) ≤ z
  upper : z < 2^(2^(r+4605))

def ScoreFacts (z : Nat) : Prop := ScoreData z hitExponent totalPower

private theorem pack_score {z r g : Nat}
    (a : HasTop z (g+10)) (b : z % 2^3072 = scoreLow)
    (c : g % 2^3071 = powerLow) (d : BinaryScale z (r+4603+2)) : ScoreData z r g := by
  rw [show r+4603+2=r+4605 by omega] at d
  have bounds := aligned_bounds (g:=g) (r:=r) a.1 d c
  exact ⟨a,b,c,bounds.1,bounds.2.1,bounds.2.2⟩

private theorem material {s : Queue} {E past vs : List Nat} (h : Witness s E past vs) :
    ScoreData (queueScore s) hitExponent (powerAt hitLevel (hitIndex+4) past.sum) := by
  have a := h.digits
  have ratio : Ratios295 s past (hitExponent+4603) (q*2^hitExponent) := by
    rw [h.prior]
    exact Scale295.ratios h.level h.marks
  have sc := scale295 h.written h.gate h.history ratio
    (show NearScore s (queueScore s) by unfold NearScore; omega)
  exact pack_score (r:=hitExponent) a.2.1 h.score_low (h.power_low a.1) sc

theorem Witness.score {s : Queue} {E past vs : List Nat} (h : Witness s E past vs) :
    ScoreFacts (queueScore s) := by
  have data := material h
  rw [h.total] at data
  exact data

theorem scored295 :
    ∃ time tape z, 53561 < time ∧ FirstHalt time ∧ ReachesIn tm time blank tape ∧
      tape.q = .Z ∧ HasScore tape z ∧ z ≤ time ∧ ScoreFacts z := by
  obtain ⟨s,E,past,vs,h⟩ := witnessed
  obtain ⟨time,tape,gt,first,path,halt,score⟩ := from_queue_scored h.written h.gate
  exact ⟨time,tape,queueScore s,gt,first,path,halt,score,score.le_steps path,h.score⟩

#print axioms scored295
end Check295.Exact
