import Geo295

/-!
An inhomogeneous separation certificate. Errors are bounded uniformly for
all exponents; only the coefficient of M needs a size bound.
-/
namespace Check295.Arith
set_option autoImplicit false

def U : Int := 597851287942581977210122210876671648802600337260857449734788305188486790685269267962155840664981558626720654155769369721012096504927439630511183517449651457968371304861425731706569974552645069664352946528450314635892027307889697750613994028671271558122001893469836476918094149803
def V : Int := 861157006231517268775082145222568688812786687653406052106394240160644584218389654309844614866534810168794379474298857664574614820902484217343256246097528673047941940694096506067451883279467374651139146661336584886064842867713767329666954693031748965967053481295739019312400707447
def Tgap : Int := max (V*M-U*P) (U*P-V*M)
def G : Int := 2^1280

def Sep (K : Int) : Prop :=
  H*Tgap + V*G < V*K-(V*K/P)*P ∧
  V*K-(V*K/P)*P < P - (H*Tgap + V*G)

theorem sep1 : Sep C := by unfold Sep; decide +kernel
theorem sep2 : Sep (C+D3) := by unfold Sep; decide +kernel
theorem sep3 : Sep (C+D7) := by unfold Sep; decide +kernel
theorem sep1' : Sep (C-A) := by unfold Sep; decide +kernel
theorem sep2' : Sep (C+D3-A) := by unfold Sep; decide +kernel
theorem sep3' : Sep (C+D7-A) := by unfold Sep; decide +kernel

theorem gap_identity (j z K a : Int) :
    V*(j*M-K-z*P) = j*(V*M-U*P)-(V*K-a*P)+(j*U-V*z-a)*P := by
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc]
  rw [Int.mul_left_comm j V M]
  omega

def Far (x : Int) := x + G ≤ 0 ∨ G ≤ x

theorem separated {K : Int} (hs : Sep K) (j z : Int) (hj : 0 ≤ j) (hh : j ≤ H) :
    Far (j*M-K-z*P) := by
  let a := V*K/P
  have hT : 0 ≤ Tgap := by decide +kernel
  have hT' : V*M-U*P ≤ Tgap := by decide +kernel
  have hT'' : -Tgap ≤ V*M-U*P := by decide +kernel
  have h1 := Int.mul_le_mul_of_nonneg_left hT' hj
  have h2 := Int.mul_le_mul_of_nonneg_left hT'' hj
  rw [Int.mul_neg] at h2
  have h3 := Int.mul_le_mul_of_nonneg_right hh hT
  have hP : 0 ≤ P := by decide +kernel
  have hV : 0 < V := by decide +kernel
  have h4 : H*Tgap + V*G < V*K-a*P := hs.1
  have h5 : V*K-a*P < P - (H*Tgap + V*G) := hs.2
  by_cases h : j*U-V*z-a ≤ 0
  · left
    apply Int.le_of_mul_le_mul_left _ hV
    have h6 := Int.mul_le_mul_of_nonneg_right h hP
    rw [Int.zero_mul] at h6
    rw [Int.mul_add, gap_identity _ _ _ a, Int.mul_zero]
    omega
  · right
    apply Int.le_of_mul_le_mul_left _ hV
    have h6 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ j*U-V*z-a by omega) hP
    rw [Int.one_mul] at h6
    rw [gap_identity _ _ _ a]
    omega

end Check295.Arith
