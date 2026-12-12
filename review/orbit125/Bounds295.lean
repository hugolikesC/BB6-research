import Gap295
import Start295

/-!
Uniform comparison of Fibonacci expressions and the actual queue entries.
A `Near` witness is a pair of small-width integer bounds on scaled powers.
-/
namespace Check295.Arith
open Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 30000
set_option maxHeartbeats 900000

def E : Int := (H:Int)+100000

def Near (x : Nat) (z : Int) : Prop :=
  ∃ l u : Nat, Fits x 1 prec l u ∧ z-E ≤ (l:Int) ∧ (u:Int) ≤ z+E

theorem near_series (j i : Nat) (hj : j ≤ 5) (hi : i ≤ H) :
    Near (series 20000 j i) (((20000+i:Nat):Int)*M+shift j) := by
  obtain ⟨h0,h1,h2,h3⟩ := start hj
  have hf := fit_growth (series 20000 j) r s d prec (baseLo j) (baseHi j) M.toNat i
    (by decide +kernel) (series_rec _ _) (by decide +kernel) (by decide +kernel)
    h1 h2 h0 r_fit s_fit
  refine ⟨_,_,hf,?_⟩
  have hm : 0 ≤ M := by decide +kernel
  have hu : 0 ≤ 20000*M+shift j+100000 := by omega
  unfold E baseLo baseHi
  simp only [Int.ofNat_add, Int.ofNat_mul, Int.toNat_of_nonneg hm,
    Int.toNat_of_nonneg h3, Int.toNat_of_nonneg hu, Int.ofNat_one,
    Int.add_mul, Int.one_mul, Int.mul_comm M]
  omega

theorem fit_one (p : Nat) : Fits 1 1 p 0 1 := by
  simp [Fits]

theorem fit_digit (b : Nat) (hb : 1 ≤ b ∧ b ≤ 3) :
    Fits (2^b-1) 1 prec (D b).toNat ((D b).toNat+1) ∧ 0 ≤ D b := by
  have ha : b=1 ∨ b=2 ∨ b=3 := by omega
  rcases ha with rfl|rfl|rfl
  · exact ⟨fit_one prec, by decide +kernel⟩
  · exact ⟨three_fit, by decide +kernel⟩
  · exact ⟨seven_fit, by decide +kernel⟩

theorem fit_exact_pow (e p : Nat) : Fits (2^e) 1 p (e*p) (e*p) := by
  simp [Fits,Nat.pow_mul]

theorem Near.scale {x : Nat} {z : Int} (hx : Near x z) (e : Nat) :
    Near (x*2^e) (z+(e:Int)*P) := by
  obtain ⟨l,u,hf,h1,h2⟩ := hx
  have ht := fit_mul hf (fit_exact_pow e prec)
  rw [Nat.mul_one] at ht
  refine ⟨_,_,ht,?_⟩
  simp only [Int.ofNat_add,Int.ofNat_mul,prec_eq]
  omega

def core (b e : Nat) : Nat := (2^b-1)*q*2^e
def target (b e : Nat) : Int := D b+L+(e:Int)*P

theorem near_core (b e : Nat) (hb : 1 ≤ b ∧ b ≤ 3) :
    Near (core b e) (target b e) := by
  unfold core target
  apply Near.scale
  obtain ⟨h,hD⟩ := fit_digit b hb
  have hf := fit_mul h q_fit
  rw [Nat.mul_one] at hf
  refine ⟨_,_,hf,?_⟩
  have hl : 0 ≤ L := by decide +kernel
  simp only [Int.ofNat_add,Int.toNat_of_nonneg hl,Int.toNat_of_nonneg hD,Int.ofNat_one]
  unfold E
  omega

def little : Nat := 2^13680
def splitPower : Nat := 2^13200

theorem compare_split {x y l u m v w : Nat}
    (hx : Fits x 1 prec l u) (hy : Fits y 1 prec m v)
    (h : v+splitPower+1 ≤ l)
    (hw : 2*little*w ≤ y ∨ (2*little+1)*w ≤ x) : y+w < x := by
  apply buffer (by decide +kernel : 0<little) _ hw
  apply Nat.lt_of_not_ge
  intro hbad
  have he := Nat.pow_le_pow_left hbad splitPower
  rw [Nat.mul_pow 2 (y^little), ← Nat.pow_mul y, ← Nat.pow_mul x,
    show little*splitPower=prec by decide +kernel] at he
  unfold Fits at hx hy
  simp only [Nat.one_pow, Nat.mul_one] at hx hy
  have hl : 2^(v+splitPower) < 2^l :=
    (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr h
  rw [Nat.pow_add, Nat.mul_comm] at hl
  exact Nat.not_le_of_gt hl (Nat.le_trans (Nat.le_trans hx.1 he)
    (Nat.mul_le_mul_left _ hy.2))

def W (e : Nat) : Nat := 2^13060*2^e

theorem core_big (b e : Nat) (hb : 1 ≤ b ∧ b ≤ 3) :
    (2*little+1)*W e ≤ core b e := by
  have hd : 1 ≤ 2^b-1 := by
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hb.1
    omega
  unfold W core
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (show (2*little+1)*2^13060 ≤ q by decide +kernel)
  exact Nat.le_mul_of_pos_left q hd

theorem core_close {e margin v : Nat} {m : Mark}
    (hb : 1 ≤ m.bits ∧ m.bits ≤ 3) (hm : margin ≤ H)
    (hc : Covers q margin e m v) :
    core m.bits e + 100 < v+W e ∧ v+100 < core m.bits e + W e := by
  have hd : 2^m.bits-1 ≤ 7 := by
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hb.2
    omega
  have ht := Nat.mul_le_mul hd hm
  have hs : (2^m.bits-1)*margin + 101 ≤ 2^13060 := by
    have : 7*H+101 ≤ 2^13060 := by decide +kernel
    omega
  have he := Nat.mul_le_mul_right (2^e) hs
  rw [Nat.add_mul] at he
  have hp := Nat.mul_le_mul_left 101 (Nat.two_pow_pos e)
  obtain ⟨_,h1,h2⟩ := hc
  rw [← Nat.mul_assoc, Nat.mul_sub, Nat.sub_mul] at h1
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.add_mul] at h2
  unfold core W
  omega

def Dir (v x : Nat) (z : Int) : Prop :=
  (z < 0 → x+100 < v) ∧ (0 ≤ z → v+100 < x)

theorem Dir.split {v x : Nat} {z : Int} (hd : Dir v x z) :
    x+100 < v ∨ v+100 < x := by
  by_cases h : z < 0
  · exact .inl (hd.1 h)
  · exact .inr (hd.2 (by omega))

theorem directional {e margin v x : Nat} {m : Mark} {z : Int}
    (hb : 1 ≤ m.bits ∧ m.bits ≤ 3) (hm : margin ≤ H)
    (hc : Covers q margin e m v) (hx : Near x z) (hg : Far (z-target m.bits e)) :
    Dir v x (z-target m.bits e) := by
  have hs : 2*E+splitPower+1 ≤ G := by decide +kernel
  have hG : 0 < G := by decide +kernel
  have hw := core_big m.bits e hb
  have hw' : 2*little*W e ≤ core m.bits e := by rw [Nat.add_mul] at hw; omega
  obtain ⟨hlo,hhi⟩ := core_close hb hm hc
  obtain ⟨a,b,hf,h1,h2⟩ := near_core _ e hb
  obtain ⟨l,u,hx',h3,h4⟩ := hx
  unfold Far at hg
  constructor
  · intro hz
    have hu : u+splitPower+1 ≤ a := by omega
    have := compare_split hf hx' hu (.inr hw)
    omega
  · intro hz
    have hl : b+splitPower+1 ≤ l := by omega
    have := compare_split hx' hf hl (.inl hw')
    omega

end Check295.Arith
