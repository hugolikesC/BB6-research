import gscore.Aging
import score.Magnitude295

/-!
For any extension of a sufficiently long queue, propagate two integer
bounds on the final sum divided by its exact exponent factor. The error
budget pays for the local drift and the residual error of the next row.
-/
namespace Bell295.Aging
set_option autoImplicit false
set_option maxHeartbeats 1800000

def budget (s : Queue) := 32*(pace s * energy s)

def Window (s : Queue) (lo hi : Nat) : Prop :=
  32768 ≤ capacity s.Q ∧
  capacity s.Q*lo + budget s ≤ capacity s.Q*s.Q.sum ∧
  capacity s.Q*s.Q.sum + budget s ≤ capacity s.Q*hi

private theorem energy_room {s : Queue} (wide : 32768 ≤ capacity s.Q) :
    5*(charge s + 8*capacity s.Q + 1056*(s.Q.sum + 4*register s)) ≤
      6*energy s := by
  have h := Nat.mul_le_mul_right (register s) wide
  unfold energy charge
  simp only [Nat.mul_add]
  omega

theorem Growth.energy_bound {s t : Queue} {m a : Nat} (g : Growth s t m a)
    (wide : 32768 ≤ capacity s.Q) :
    5*energy t ≤ 6*m*energy s := by
  have one : energy t ≤ m*(charge s + 8*capacity s.Q + 1056*(s.Q.sum + 4*register s)) := by
    rw [energy,Nat.mul_add m _ (1056*_ : Nat),Nat.mul_left_comm m 1056]
    have fee := g.fee
    have top := g.top
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left 5 one)
  rw [Nat.mul_left_comm 5 m, Nat.mul_comm 6 m, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (energy_room wide)

theorem Growth.pays {s t : Queue} {m a : Nat} (g : Growth s t m a)
    (wide : 32768 ≤ capacity s.Q) :
    budget t + a*m*(4*charge s) ≤ a*m*budget s := by
  have bound : 20*(pace t*energy t) ≤ 18*(pace s*(a*m*energy s)) := by
    calc
      _ = (4*pace t)*(5*energy t) := by
        rw [show (20:Nat)=4*5 by decide]; ac_rfl
      _ ≤ (3*a*pace s)*(6*m*energy s) := Nat.mul_le_mul g.ratio (g.energy_bound wide)
      _ = _ := by rw [show (18:Nat)=3*6 by decide]; ac_rfl
  have enough := Nat.mul_le_mul_right (a*m*energy s) (pace_bounds s).1
  have comp := Nat.mul_le_mul_left (a*m) (show charge s ≤ energy s by unfold energy; omega)
  unfold budget
  rw [Nat.mul_left_comm (a*m) 4,Nat.mul_left_comm (a*m) 32,Nat.mul_left_comm (a*m) (pace s)]
  omega

private theorem drift_allowance (s : Queue) :
    capacity s.Q*(4*register s) + 2*age s.Q ≤ 4*charge s := by
  unfold charge
  rw [Nat.mul_left_comm (capacity s.Q) 4]
  simp only [Nat.mul_add]
  omega

theorem Growth.drift {s t : Queue} {m a : Nat} (g : Growth s t m a) (positive : 1 ≤ m) :
    capacity s.Q*t.Q.sum ≤ m*(capacity s.Q*s.Q.sum) + m*(4*charge s) ∧
    m*(capacity s.Q*s.Q.sum) ≤ capacity s.Q*t.Q.sum + m*(4*charge s) := by
  obtain ⟨v,loss,age_v⟩ := g.loss
  have allowance := drift_allowance s
  have slack := Nat.mul_le_mul_left m allowance
  rw [Nat.mul_add] at slack
  have fee := Nat.mul_le_mul_right (2*age s.Q) positive
  rw [Nat.one_mul] at fee
  have low := Nat.mul_le_mul_left (capacity s.Q) loss
  rw [Nat.mul_left_comm _ m,Nat.mul_add (capacity s.Q),Nat.mul_add (capacity s.Q),
    Nat.mul_left_comm (capacity s.Q) m] at low
  have high := Nat.mul_le_mul_left (capacity s.Q) g.top
  rw [Nat.mul_left_comm _ m,Nat.mul_add (capacity s.Q),Nat.mul_add m] at high
  exact ⟨by omega,by omega⟩

theorem Window.step {s t : Queue} {E : List Nat} {lo hi : Nat}
    (w : Window s lo hi) (st : Step s E t) :
    Window t (2^rowBits E*lo) (2^rowBits E*hi) := by
  obtain ⟨a,g⟩ := growth st
  obtain ⟨wide,bot,top⟩ := w
  have prod (x : Nat) : capacity t.Q*(2^rowBits E*x) = a*2^rowBits E*(capacity s.Q*x) := by
    rw [g.cap]; ac_rfl
  have ⟨high,low⟩ := g.drift (Nat.pow_pos (by decide))
  have pay := g.pays wide
  have h := Nat.mul_le_mul_left a high
  have l := Nat.mul_le_mul_left a low
  rw [Nat.mul_add,← Nat.mul_assoc a _ (capacity s.Q*_),
    ← Nat.mul_assoc a _ (4*charge s),← Nat.mul_assoc a _ t.Q.sum,← g.cap] at h l
  have lo' := Nat.mul_le_mul_left (a*2^rowBits E) bot
  have hi' := Nat.mul_le_mul_left (a*2^rowBits E) top
  rw [Nat.mul_add] at lo' hi'
  refine ⟨?_,?_,?_⟩
  · have a1 := Nat.mul_le_mul_right (capacity s.Q) g.pos
    rw [Nat.one_mul] at a1
    rw [g.cap]
    exact Nat.le_trans wide a1
  · rw [prod]
    omega
  · rw [prod]
    omega

theorem Window.trace {s t : Queue} {E : List Nat} {lo hi e : Nat}
    (w : Window s lo hi) (h : Weighted s E t e) :
    Window t (2^e*lo) (2^e*hi) := by
  induction h generalizing lo hi with
  | done => simpa using w
  | @next s u t x y k step tail ih =>
    rw [Nat.pow_add,Nat.mul_comm (2^rowBits x) (2^k),Nat.mul_assoc,Nat.mul_assoc]
    exact ih (w.step step)

theorem Window.sum {s : Queue} {lo hi : Nat} (w : Window s lo hi) :
    lo ≤ s.Q.sum ∧ s.Q.sum ≤ hi := by
  obtain ⟨_,bot,top⟩ := w
  exact ⟨Nat.le_of_mul_le_mul_left (by exact Nat.le_trans (Nat.le_add_right _ _) bot)
      (cap_pos s.Q),
    Nat.le_of_mul_le_mul_left (by exact Nat.le_trans (Nat.le_add_right _ _) top)
      (cap_pos s.Q)⟩

/-- The budget also absorbs the additive part of the final score. -/
theorem Window.score {s : Queue} {lo hi : Nat}
    (w : Window s lo hi) (g : Gate s) :
    16*lo ≤ queueScore s ∧ queueScore s ≤ 16*hi := by
  obtain ⟨_,bot,top⟩ := w
  have bal := g.score_balance
  rw [tailOnes_eq] at bal
  have base := B_lower (s.n+1)
  have inc := fibB_succ_gt s.n
  let r := register s + s.Q.length + 100
  have h1 : queueScore s ≤ 16*s.Q.sum + 4*r := by unfold r register; omega
  have h2 : 16*s.Q.sum ≤ queueScore s + 4*r := by unfold r register; omega
  have bud : capacity s.Q*r ≤ budget s := by
    have h := Nat.mul_le_mul_right (energy s) (pace_bounds s).1
    have k : capacity s.Q*r ≤ energy s := by unfold r energy charge; omega
    unfold budget
    omega
  have b1 := Nat.mul_le_mul_left (capacity s.Q) h1
  have b2 := Nat.mul_le_mul_left (capacity s.Q) h2
  rw [Nat.mul_add,Nat.mul_left_comm _ 16,Nat.mul_left_comm (capacity s.Q) 4] at b1 b2
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (cap_pos s.Q)
    rw [Nat.mul_left_comm _ 16]
    omega
  · apply Nat.le_of_mul_le_mul_left _ (cap_pos s.Q)
    rw [Nat.mul_left_comm _ 16]
    omega

#print axioms Window.score
end Bell295.Aging
