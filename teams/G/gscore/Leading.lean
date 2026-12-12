import gscore.Discount
import writer.Certificate

/-!
After the first 3,072 emissions, every future gate has the same leading
3,048 score bits. Only the exact row weight of the suffix is variable.
-/
namespace Bell295.Aging
open Writer
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 8192

def checkpoint : Queue := ⟨14,anchor.cfg.Q,1272⟩
def radius : Nat := 2^1553
def leading : Nat := baseSum / 2^1556

def HasTop (z bits : Nat) : Prop :=
  IsLength z bits ∧ 3048 ≤ bits ∧
    2^(bits-3048)*leading ≤ z ∧ z < 2^(bits-3048)*(leading+1)

-- A single kernel pass over the concrete warm queue computes the age
-- and its capacity. The rest of the proof never unfolds that queue.
theorem initial_data :
    checkpoint.Q.length = 3069 ∧ age checkpoint.Q ≤ 2^4606 := by decide +kernel

theorem initial_window : Window checkpoint (baseSum-radius) (baseSum+radius) := by
  have len := initial_data.1
  have old := initial_data.2
  have cap : capacity checkpoint.Q = 2^3069 := by rw [capacity,len]
  have sum : checkpoint.Q.sum = baseSum := setup.2
  have reg : register checkpoint = 3854 := by decide +kernel
  have fast : pace checkpoint = 2 := by decide +kernel
  have room : budget checkpoint ≤ capacity checkpoint.Q * radius := by
    rw [budget,energy,charge,fast,reg,cap,len,sum]
    calc
      _ ≤ 32*(2*((2^3069*(3854+3069+100)+2*(2^4606)) + 1024*baseSum)) :=
        Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left 2
          (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left 2 old))
            (Nat.le_refl _)))
      _ ≤ _ := by decide +kernel
  have thin : radius ≤ baseSum := by decide +kernel
  unfold Window
  rw [sum]
  refine ⟨by rw [cap]; decide +kernel,?_,?_⟩
  · have k := Nat.add_le_add (Nat.le_refl (capacity checkpoint.Q*(baseSum-radius))) room
    rw [← Nat.mul_add,Nat.sub_add_cancel thin] at k
    exact k
  · rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_refl _) room

theorem initial_weight : Weighted seed warmOutputs checkpoint 4598 := by
  obtain ⟨e,w⟩ := (show Writes seed warmOutputs checkpoint from setup.1).weighted
  have h := w.ledger.2
  rw [initial_data.1,anchor_facts.2.2.2.2] at h
  change 2*e + 14 + 4 = 2*3072 + 3069 + 1 at h
  have eq : e = 4598 := by omega
  subst e
  exact w

private theorem rounding :
    2^4607 ≤ 16*(baseSum-radius) ∧ 16*(baseSum+radius) < 2^4608 ∧
    2^1560*leading ≤ 16*(baseSum-radius) ∧ 16*(baseSum+radius) < 2^1560*(leading+1) := by
  decide +kernel

theorem leading_size : IsLength leading 3048 := by
  unfold IsLength
  decide +kernel

theorem top_of_bounds {z e : Nat} (lo : 16*(2^e*(baseSum-radius)) ≤ z)
    (hi : z ≤ 16*(2^e*(baseSum+radius))) :
    HasTop z (4598+e+10) := by
  have pos : 0 < (2:Nat)^e := Nat.pow_pos (by decide)
  rw [Nat.mul_left_comm 16] at lo hi
  obtain ⟨a,b,c,d⟩ := rounding
  refine ⟨⟨by omega,?_,?_⟩,by omega,?_,?_⟩
  · rw [show 4598+e+10-1=e+4607 by omega,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) lo
  · rw [show 4598+e+10=e+4608 by omega,Nat.pow_add]
    exact Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_left b pos)
  · rw [show 4598+e+10-3048=e+1560 by omega,Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ c) lo
  · rw [show 4598+e+10-3048=e+1560 by omega,Nat.pow_add,Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_left d pos)

theorem combine {s t u : Queue} {L R : List Nat} {i j : Nat}
    (a : Weighted s L t i) (b : Weighted t R u j) :
    Weighted s (L ++ R) u (i+j) := by
  induction a with
  | done => simpa using b
  | next h _ ih =>
    rw [List.append_assoc,Nat.add_assoc]
    exact .next h (ih b)

theorem from_checkpoint {s : Queue} {tail : List Nat}
    (path : Writes checkpoint tail s) (gate : Gate s) :
    ∃ e, Weighted seed (warmOutputs ++ tail) s e ∧ HasTop (queueScore s) (e+10) := by
  obtain ⟨j,w⟩ := path.weighted
  have bounds := (initial_window.trace w).score gate
  exact ⟨_,combine initial_weight w,top_of_bounds bounds.1 bounds.2⟩

#print axioms from_checkpoint
end Bell295.Aging
