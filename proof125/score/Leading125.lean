import score.Charge125

/-!
The line 125 score has a fixed prefix of 20,439 binary digits, even
though the count of remaining digits involves the final queue. This
specializes the sum-window argument of teams/G/gscore/Leading.lean
using the new warm charge bound.
-/
namespace Bell295.Leading125
open Bell295.Writer Bell295.Aging
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 40000

def leading : Nat := baseSum / 2^10276

def HasTop (z bits : Nat) : Prop :=
  IsLength z bits ∧ 20439 ≤ bits ∧
    2^(bits-20439)*leading ≤ z ∧ z < 2^(bits-20439)*(leading+1)

theorem leading_size : IsLength leading 20439 := by
  unfold IsLength
  decide +kernel

private theorem rounding :
    2^30718 ≤ 16*(baseSum-radius) ∧ 16*(baseSum+radius) < 2^30719 ∧
    2^10280*leading ≤ 16*(baseSum-radius) ∧
    16*(baseSum+radius) < 2^10280*(leading+1) := by decide +kernel

theorem top_of_bounds {z e : Nat} (lo : 16*(2^e*(baseSum-radius)) ≤ z)
    (hi : z ≤ 16*(2^e*(baseSum+radius))) :
    HasTop z (30708+e+11) := by
  have pos : 0 < (2:Nat)^e := Nat.pow_pos (by decide)
  rw [Nat.mul_left_comm 16] at lo hi
  obtain ⟨a,b,c,d⟩ := rounding
  refine ⟨⟨by omega,?_,?_⟩,by omega,?_,?_⟩
  · rw [show 30708+e+11-1=e+30718 by omega,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) lo
  · rw [show 30708+e+11=e+30719 by omega,Nat.pow_add]
    exact Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_left b pos)
  · rw [show 30708+e+11-20439=e+10280 by omega,Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ c) lo
  · rw [show 30708+e+11-20439=e+10280 by omega,Nat.pow_add,Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_left d pos)

private theorem combine {s t u : Queue} {L R : List Nat} {i j : Nat}
    (a : Weighted s L t i) (b : Weighted t R u j) :
    Weighted s (L ++ R) u (i+j) := by
  induction a with
  | done => simpa using b
  | next h _ ih =>
    rw [List.append_assoc,Nat.add_assoc]
    exact .next h (ih b)

/-- Here K includes the four original queue entries, and D counts each
original consumed value once, without any subsequent increments. -/
def weightAt (N K D : Nat) : Nat :=
  (3*fib (N+4) - N - 4*K - 37 - 3*D)/2

theorem terminal_weight {s : Queue} {E past : List Nat} {w : Nat}
    (path : Weighted seed125 E s w) (gate : Gate s)
    (hist : seed125.Q ++ E = past ++ s.Q) :
    w = weightAt s.n past.length past.sum ∧
    s.Q.length + 9 + past.sum + 2*past.length = fib (s.n+4) ∧
    2*w + s.n + 4*past.length + 37 + 3*past.sum = 3*fib (s.n+4) := by
  obtain ⟨a,b,c⟩ := path.general_terminal gate hist
  change fib (s.n+4) = 13 + past.sum + past.length + E.length at a
  change 2*w + s.n + past.length = 3*E.length+2 at b
  change s.Q.length + past.length = 4 + E.length at c
  unfold weightAt
  omega

theorem terminal_top {s : Queue} {E vs : List Nat}
    (path : Writes seed125 E s) (gate : Gate s)
    (hist : seed125.Q ++ E = (seed125.Q ++ warmOutputs ++ vs) ++ s.Q) :
    let past := seed125.Q ++ warmOutputs ++ vs
    let w := weightAt s.n past.length past.sum
    Weighted seed125 E s w ∧ HasTop (queueScore s) (w+11) ∧
      s.Q.length + 9 + past.sum + 2*past.length = fib (s.n+4) := by
  obtain ⟨j,tail⟩ := (post_anchor path hist).weighted
  have bounds := (checkpoint_window.trace tail).score gate
  have top := top_of_bounds bounds.1 bounds.2
  have full := combine checkpoint_weight tail
  have eq : E = warmOutputs ++ (vs ++ s.Q) := by
    simp only [List.append_assoc] at hist
    exact tail_eq hist
  rw [← eq] at full
  obtain ⟨value,len,_⟩ := terminal_weight full gate hist
  rw [value] at top full
  exact ⟨full,top,len⟩

#print axioms leading_size
#print axioms terminal_top
end Bell295.Leading125
