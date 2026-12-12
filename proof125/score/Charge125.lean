import score.WarmFacts125
import gscore.Discount

/-!
A coarse upper bound on the position-weighted charge suffices at the warm
checkpoint. The proof avoids evaluating the age of a twenty-thousand-item
queue. It only needs the count, sum, register, and weight of the warm path.
-/
namespace Bell295.Leading125
open Bell295.Writer Bell295.Aging
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 40000

def toll (s : Queue) (M : Nat) := 8*capacity s.Q + 32*(s.Q.sum+4*M)

private theorem cap_step {s t : Queue} {a : List Nat} (h : Step s a t) :
    capacity t.Q ≤ 2^(rowBits a)*capacity s.Q := by
  have le : t.Q.length ≤ rowBits a + s.Q.length := by
    cases h <;>
      simp only [List.length_append,List.length_cons,List.length_nil,rowBits] <;> omega
  rw [capacity,capacity,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) le

private theorem advance {s t : Queue} {a : List Nat} (h : Step s a t)
    {M : Nat} (top : register t ≤ M) :
    register s ≤ M ∧
    toll t M ≤ 2^(rowBits a)*toll s M ∧
    charge t ≤ 2^(rowBits a)*(charge s+toll s M) := by
  let m := 2^rowBits a
  obtain ⟨le,scaled,_⟩ := h.envelope
  have sum : t.Q.sum + 4*M ≤ m*(s.Q.sum+4*M) := by
    rw [Nat.mul_comm m]
    exact scaled M top
  obtain ⟨_,g⟩ := growth h
  refine ⟨Nat.le_trans le top,?_,?_⟩
  · calc
      toll t M ≤ 8*(m*capacity s.Q)+32*(m*(s.Q.sum+4*M)) :=
        Nat.add_le_add (Nat.mul_le_mul_left 8 (cap_step h)) (Nat.mul_le_mul_left 32 sum)
      _ = m*toll s M := by
        rw [toll,Nat.mul_add m (8*capacity s.Q),Nat.mul_left_comm 8 m,Nat.mul_left_comm 32 m]
  · have lower : t.Q.sum ≤ m*(s.Q.sum+4*M) := Nat.le_trans (Nat.le_add_right _ _) sum
    calc
      charge t ≤ m*(charge s+8*capacity s.Q)+32*t.Q.sum := g.fee
      _ ≤ m*(charge s+8*capacity s.Q)+32*(m*(s.Q.sum+4*M)) :=
        Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 32 lower)
      _ = m*(charge s+toll s M) := by
        rw [toll,Nat.mul_left_comm 32 m,← Nat.mul_add,Nat.add_assoc]

/-- The number 2·length − weight pays for each row at least once.
It pays exactly once per row throughout the warm interval. -/
theorem charge_trace {s t : Queue} {E : List Nat} {e M : Nat}
    (path : Weighted s E t e) (top : register t ≤ M) :
    e ≤ 2*E.length ∧ register s ≤ M ∧
    charge t ≤ 2^e*(charge s+toll s M*(2*E.length-e)) := by
  induction path with
  | done => simp [top]
  | @next s u t a b k h _ ih =>
    have one : 1+rowBits a ≤ 2*a.length := by
      cases h <;> simp only [List.length_cons,List.length_nil,rowBits] <;> decide
    obtain ⟨bound,mid,rest⟩ := ih top
    obtain ⟨small,cost,step⟩ := advance h mid
    rw [List.length_append]
    refine ⟨by omega,small,?_⟩
    rw [Nat.pow_add,Nat.mul_comm (2^rowBits a),Nat.mul_assoc]
    apply Nat.le_trans rest
    apply Nat.mul_le_mul_left
    let m := 2^rowBits a
    calc
      _ ≤ m*(charge s+toll s M) + (m*toll s M)*(2*b.length-k) :=
        Nat.add_le_add step (Nat.mul_le_mul_right _ cost)
      _ = m*(charge s+toll s M*(1+(2*b.length-k))) := by
        rw [Nat.mul_add (toll s M) 1,Nat.mul_one,← Nat.add_assoc,
          Nat.mul_add m (charge s+toll s M),Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left m (Nat.add_le_add (Nat.le_refl _)
        (Nat.mul_le_mul_left _ (by omega)))

def radius := (2:Nat)^10274

theorem checkpoint_budget : budget checkpoint ≤ capacity checkpoint.Q * radius := by
  have reg : register checkpoint = 26559 := by decide +kernel
  have upper := (charge_trace checkpoint_weight (Nat.le_of_eq reg)).2.2
  rw [anchor_facts.2.2.2.2] at upper
  have exactCharge : charge seed125 = 2218 := by decide +kernel
  have exactToll : toll seed125 26559 = 3402592 := by decide +kernel
  rw [exactCharge,exactToll] at upper
  have mode : pace checkpoint = 2 := by decide +kernel
  have sum : checkpoint.Q.sum = baseSum := setup.2
  rw [budget,energy,mode,sum,capacity,checkpoint_length]
  exact Nat.le_trans
    (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left 2 (Nat.add_le_add upper (Nat.le_refl _))))
    (by decide +kernel)

theorem checkpoint_window : Window checkpoint (baseSum-radius) (baseSum+radius) := by
  have sum : checkpoint.Q.sum = baseSum := setup.2
  have thin : radius ≤ baseSum := by decide +kernel
  have room := checkpoint_budget
  unfold Window
  rw [sum]
  refine ⟨by rw [capacity,checkpoint_length]; decide +kernel,?_,?_⟩
  · have k := Nat.add_le_add (Nat.le_refl (capacity checkpoint.Q*(baseSum-radius))) room
    rw [← Nat.mul_add,Nat.sub_add_cancel thin] at k
    exact k
  · rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_refl _) room

#print axioms charge_trace
#print axioms checkpoint_window
end Bell295.Leading125
