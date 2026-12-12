import gtime.Place
import score.DecimalCert295

/-!
A single raw first halt with exact binary lengths, leading bits, scores
and second lengths in bases two and ten. The mixed-base comparison uses
the group's certificate for 10^d relative to the writer scale.
-/
namespace Check295.Exact
open Bell295 Bell295.Clock Bell295.Writer Bell295.Aging
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
set_option exponentiation.threshold 16384

def WidthBand (r g : Nat) : Prop := 4*(2*g+22) ≤ 9*2^(r+4604)

private theorem narrow {s : Queue} {L : List Nat} {q g r : Nat}
    (ratio : Ratios295 s L (r+4603) q)
    (eq : 2*g + (s.n-1) + 4*L.length + 3*(8+L.sum) = 3*fib (s.n+4)) :
    WidthBand r g := by
  unfold WidthBand
  unfold Ratios295 Ratios at ratio
  rw [show r+4604=r+4603+1 by omega, Nat.pow_succ]
  omega

theorem Witness.narrow {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    WidthBand hitExponent totalPower := by
  unfold totalPower
  have ratio : Ratios295 s past (hitExponent+4603) (q*2^hitExponent) := by
    rw [w.prior]
    exact Scale295.ratios w.level w.marks
  have bound := Check295.Exact.narrow (r:=hitExponent) ratio
    (w.digits.1.terminal w.gate w.history).2.1
  rw [w.total] at bound
  exact bound

/-- The upper and lower endpoints use the leading term of the ledger,
whereas a bit-length-only upper bound loses a factor close to two. -/
structure TimeData (T r g : Nat) : Prop where
  high : TimeTop T (2*g+22)
  scale : IsLength (2*g+22) (r+4606)
  lower : 2^(2^(r+4605)) ≤ T
  upper : T < 2^(2^(r+4606))
  tight : 4*(2*g+22) ≤ 9*2^(r+4604)

def timeBits : Nat := 2*totalPower+22
def TimeFacts : Prop := TimeData exactTime hitExponent totalPower

private theorem time_data {T r g : Nat} (top : TimeTop T (2*g+22))
    (h : IsLength (g+10) (r+4605)) (le : WidthBand r g) :
    TimeData T r g := by
  unfold WidthBand at le
  have lo := h.2.1
  rw [show r+4605-1=r+4604 by omega] at lo
  have low : 2^(r+4605) < 2*g+22 := by
    rw [show r+4605=r+4604+1 by omega,Nat.pow_succ]
    omega
  have high : 2*g+22 < 2^(r+4606) := by
    rw [show r+4606=r+4604+2 by omega,Nat.pow_add 2 (r+4604)]
    omega
  refine ⟨top,⟨by omega,?_,high⟩,?_,?_,le⟩
  · rw [show r+4606-1=r+4605 by omega]
    omega
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) top.1.2.1
  · exact Nat.lt_of_lt_of_le top.1.2.2 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt high))

theorem measured_time : TimeFacts := by
  obtain ⟨s,E,past,vs,w⟩ := witnessed
  have z : ScoreData (queueScore s) hitExponent totalPower := w.score
  exact time_data w.time_top z.scale w.narrow

private theorem decimal_cap {T : Nat} (pos : 0 < T) (b : Nat) (high : T < 10^b) :
    ∃ k, k ≤ b ∧ IsDecimalLength T k := by
  induction b with
  | zero => rw [Nat.pow_zero] at high; omega
  | succ b ih =>
    by_cases h : T < 10^b
    · obtain ⟨k,le,d⟩ := ih h
      exact ⟨k,by omega,d⟩
    · exact ⟨b+1,Nat.le_refl _,by omega,show 10^b ≤ T by omega,high⟩

private theorem decimal_time {T Z r g d : Nat}
    (a : TimeData T r g) (z : DecimalScale Z d) (le : Z ≤ T)
    (base : 2^(r+4605+2) ≤ 10^(d+1)) (big : 2 ≤ d) : DecimalScale T d := by
  have size := a.tight
  have pow : (10:Nat)^2 ≤ 10^d := Nat.pow_le_pow_right (by decide) big
  rw [show r+4605+2=r+4604+3 by omega,Nat.pow_add 2 (r+4604),Nat.pow_succ 10] at base
  have narrowTime : 2*g+22 ≤ 3*(10^d-1) := by omega
  have hi : T < 10^(10^d-1) := by
    apply Nat.lt_of_lt_of_le a.high.1.2.2
    calc
      _ ≤ 2^(3*(10^d-1)) := Nat.pow_le_pow_right (by decide) narrowTime
      _ = ((2:Nat)^3)^(10^d-1) := Nat.pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (by decide) _
  obtain ⟨m,⟨mp,ml,_⟩,dp,dl,_⟩ := z
  have positive : 0 < (10:Nat)^(m-1) := Nat.pow_pos (by decide)
  obtain ⟨k,bound,dk⟩ := decimal_cap (show 0<T by omega) _ hi
  have order : m ≤ k := by
    have u := dk.2.2
    by_cases h : k < m
    · have p := Nat.pow_le_pow_right (by decide : (0:Nat)<10) (show k ≤ m-1 by omega)
      omega
    omega
  exact ⟨k,dk,dp,Nat.le_trans dl order,by omega⟩

theorem halt_profile :
    ∃ tape z, 53561 < exactTime ∧ FirstHalt exactTime ∧
      ReachesIn tm exactTime blank tape ∧ tape.q = .Z ∧ HasScore tape z ∧ z ≤ exactTime ∧
      ScoreFacts z ∧ TimeFacts ∧
      DecimalScale z Scale295.decimalLength ∧ DecimalScale exactTime Scale295.decimalLength := by
  obtain ⟨t,tape,z,gt,f,p,h,sc,le,data⟩ := scored295
  have eq := first_unique f first_halt_clock
  rw [eq] at gt p le
  have zdata : ScoreData z hitExponent totalPower := data
  have zd := Scale295.decimal (n:=z) ⟨_,zdata.high.1,zdata.scale⟩
  have td := decimal_time measured_time zd le Scale295.base_ten.2 (by decide +kernel)
  exact ⟨tape,z,gt,first_halt_clock,p,h,sc,le,data,measured_time,zd,td⟩

#print axioms measured_time
#print axioms halt_profile
end Check295.Exact
