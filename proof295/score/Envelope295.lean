import score.Ledger295

/-!
Telescope upper and lower bounds for the sum across a whole run. There is
no need to estimate the size of a consumed entry separately. The upper
bound uses only the increasing register below, and the lower bound charges
one exponent unit when a test can become pending or a take occurs.
-/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def register (s : Queue) := fibB (s.n+1) + s.x

-- For every valid row, credit is n at a test and n+1 otherwise.
def credit (s : Queue) := s.n + min 1 (s.x-1)

def Envelope (s t : Queue) (E : List Nat) (e : Nat) :=
  register s ≤ register t ∧
  (∀ M, register t ≤ M → t.Q.sum + 4*M ≤ (s.Q.sum + 4*M)*2^e) ∧
  ∃ d, e + credit s + t.Q.length = d + credit t + E.length + s.Q.length ∧
       s.Q.sum * 2^d ≤ t.Q.sum

private theorem pred_le {n : Nat} (h : 1 ≤ n) : fibB (n-1) ≤ fibB n := by
  cases n with
  | zero => omega
  | succ n => exact Nat.le_of_lt (fibB_succ_gt n)

theorem Step.envelope {s t : Queue} {E : List Nat} (h : Step s E t) :
    Envelope s t E (rowBits E) := by
  unfold Envelope
  cases h with
  | up n x Q hn hx =>
    have f : fibB (n+1+1) = fibB (n+1) + fibB n + 2 := rfl
    simp only [register,credit,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,
      List.length_append,List.length_cons,List.length_nil,upV]
    refine ⟨by omega,by intro M hm; omega,?_⟩
    by_cases test : x-fibB n-1=1
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,by omega⟩
  | take n v Q hn =>
    have f : fibB (n+2) = fibB (n+1) + fibB n + 2 := rfl
    have a := B_lower n
    simp only [register,credit,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,
      List.length_append,List.length_cons,List.length_nil,takeV]
    exact ⟨by omega,by intro M hm; omega,0,by omega,by omega⟩
  | pair n x Q hn lo hi =>
    have a := pred_le (show 1 ≤ n by omega)
    have c := fibB_succ_gt n
    simp only [register,credit,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,
      List.length_append,List.length_cons,List.length_nil,pair2,pair1]
    exact ⟨by omega,by intro M hm; omega,3,by omega,by omega⟩
  | small n v Q hn hv =>
    have a := pred_le (show 1 ≤ n by omega)
    have c := fibB_succ_gt n
    have b := B_lower n
    simp only [register,credit,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,
      List.length_append,List.length_cons,List.length_nil,small2,small1]
    exact ⟨by omega,by intro M hm; omega,2,by omega,by omega⟩
  | mid n v Q hn lo hi =>
    have c := fibB_succ_gt n
    have b := B_lower n
    simp only [register,credit,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,
      List.length_append,List.length_cons,List.length_nil,exit1,enter1]
    exact ⟨by omega,by intro M hm; omega,2,by omega,by omega⟩
  | large n v Q hn lo hi =>
    have f : fibB (n+2) = fibB (n+1) + fibB n + 2 := rfl
    have a := pred_le (show 1 ≤ n by omega)
    have b := B_lower n
    simp only [register,credit,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,
      List.length_append,List.length_cons,List.length_nil,return2,exit2,enter2,enter1]
    exact ⟨by omega,by intro M hm; omega,5,by omega,by omega⟩

theorem Weighted.envelope {s t : Queue} {E : List Nat} {e : Nat}
    (trace : Weighted s E t e) : Envelope s t E e := by
  induction trace with
  | done s =>
    exact ⟨Nat.le_refl _,by intro M hm; simp,0,by simp,by simp⟩
  | next step _ ih =>
    obtain ⟨a,u,i,ai,li⟩ := step.envelope
    obtain ⟨b,v,j,bj,lj⟩ := ih
    refine ⟨Nat.le_trans a b,?_,i+j,?_,?_⟩
    · intro M hm
      rw [Nat.pow_add,← Nat.mul_assoc]
      exact Nat.le_trans (v M hm) (Nat.mul_le_mul_right _ (u M (Nat.le_trans b hm)))
    · rw [List.length_append]
      omega
    · rw [Nat.pow_add,← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ li) lj

theorem Weighted.gate_bounds {s : Queue} {past E : List Nat} {e : Nat}
    (trace : Weighted seed E s e) (gate : Gate s)
    (history : seed.Q ++ E = past ++ s.Q) :
    ∃ d, d + s.n + past.length = e+2 ∧
      2*d + 3*(past.sum + s.n + 2*past.length) + 19 = 3*fib (s.n+4) ∧
      46*2^d ≤ s.Q.sum ∧
      s.Q.sum + 4*(fib (s.n+4)-1) ≤ (46 + 4*(fib (s.n+4)-1))*2^e := by
  obtain ⟨_,upper,d,equation,lower⟩ := trace.envelope
  have final := trace.terminal gate history
  obtain ⟨v,Q,eq,hn,_⟩ := gate
  have hx : s.x = 1 := congrArg Queue.x eq
  have reg : register s = fib (s.n+4)-1 := by
    have f : fibB (s.n+1) + 2 = fib (s.n+4) := B_fib (s.n+1)
    unfold register
    omega
  have cr : credit s = s.n := by unfold credit; rw [hx]; simp
  rw [cr] at equation
  change e + 2 + s.Q.length = d + s.n + E.length + 4 at equation
  exact ⟨d,by omega,by omega,lower,upper _ (Nat.le_of_eq reg)⟩

#print axioms Weighted.gate_bounds
end Bell295
