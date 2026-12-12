import score.Both125
import score.Value295

/-!
The two ends of the score, its exact binary length and second lengths
refer to the same explicit finite value. The low bits of the length rule
out equality at the lower power-of-two boundary.
-/
namespace Check295.Scale125
open Bell295 Bell295.Writer Bell295.ScanScore Bell295.Leading125
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 450000
set_option exponentiation.threshold 40000

def exactScore : Nat := scoreAt seed125 hitLevel
def totalPower : Nat := weightAt hitLevel (hitCount+20482) originalTotal

private theorem towers {z g k : Nat}
    (bits : IsLength z (g+11)) (scale : BinaryScale z (k+1))
    (low : g%2^3071 = weightLow) (large : 3071 ≤ k) :
    IsLength (g+11) (k+1) ∧ 2^(2^k) ≤ z ∧ z < 2^(2^(k+1)) := by
  obtain ⟨r,bs,sc⟩ := scale
  rw [← bits.unique bs] at sc
  refine ⟨sc,?_,?_⟩
  · have gt : 2^k < g+11 := by
      have le := sc.2.1
      rw [Nat.add_sub_cancel] at le
      have nz : (g+11)%2^3071 ≠ 0 := by
        rw [Nat.add_mod,low]
        decide +kernel
      have dv : (2:Nat)^3071 ∣ 2^k :=
        ⟨2^(k-3071),by rw [← Nat.pow_add,Nat.add_sub_of_le large]⟩
      have ne : 2^k ≠ g+11 := by
        intro eq
        rw [← eq,Nat.mod_eq_zero_of_dvd dv] at nz
        contradiction
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) bits.2.1
  · exact Nat.lt_of_lt_of_le bits.2.2 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt sc.2.2))

private theorem bracket {z g r : Nat}
    (bits : IsLength z (g+11)) (scale : BinaryScale z (r+30714))
    (low : g%2^3071 = weightLow) :
    IsLength (g+11) (r+30714) ∧
      2^(2^(r+30713)) ≤ z ∧ z < 2^(2^(r+30714)) := by
  have h := towers (k:=r+30713) bits scale low (by omega)
  rw [show r+30713+1=r+30714 by omega] at h
  exact h

def AtScore (n x : Nat) : Prop :=
  let w := weightAt hitLevel (hitCount+20482) originalTotal
  Variants.First Variants.tab125 n ∧ ∃ d,
    ReachesIn (Variants.jump Variants.tab125) n blank d ∧ d.q = .Z ∧
    HasScore d x ∧ x ≤ n ∧ HasTop x (w+11) ∧
    LowFacts x w originalTotal ∧
    BinaryScale x (hitExponent+30714) ∧ DecimalScale x decimalLength ∧
    2^(2^(10^3890)) < x ∧ IsLength (w+11) (hitExponent+30714) ∧
    2^(2^(hitExponent+30713)) ≤ x ∧ x < 2^(2^(hitExponent+30714))

def Recorded (n : Nat) : Prop := AtScore n exactScore

private theorem substitute {x y n : Nat} (eq : x=y)
    (h : AtScore n y) : AtScore n x :=
  Eq.mp (congrArg (AtScore n) eq.symm) h

theorem exact_ones125 : ∃ n, Recorded n := by
  obtain ⟨n,d,s,E,past,first,raw,z,score,le,scale,dec,lower,w,gate,lvl,hist,_,_,top,low⟩ :=
    score_digits
  have value := exact_value w.writes gate hist
  rw [lvl] at value
  have bounds := bracket (r:=hitExponent) top.1 scale low.2.1
  exact ⟨n,substitute value ⟨first,d,raw,z,score,le,top,low,scale,dec,lower,bounds⟩⟩

#print axioms exact_ones125
end Check295.Scale125
