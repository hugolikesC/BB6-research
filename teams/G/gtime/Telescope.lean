import gtime.Time
import gtime.Scale
import gtime.FeeBounds
import gtime.Balance

/-! The leading time coefficient for an entire queue trajectory.
The proof keeps the terminal sum X as the common error scale. -/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

theorem step_balance {R : Nat} {s t : Queue} {E : List Nat} (h : Step s E t)
    (after : Fits R t) :
    Gap (err (R^4) s.Q.sum) (3*(row s).1+potential s.Q.sum) (potential t.Q.sum) := by
  have a := after.earlier h
  cases h with
  | up n x Q hn hx =>
    have est := up_bounds a.frame (full_list a.size) (Estimate.one _ a.input)
    simp only [row,if_pos hx]
    exact balance est.1 est.2 (by decide) (by decide)
  | take n v Q hn =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have r := after.input
    change v+fibB (k+2)+3 ≤ R^4 at r
    have hv : v ≤ R^4 := by omega
    have fr : Frame (R^4) k := a.frame.lower (by change k≤k+2; omega)
    have est := take_bounds fr (tail_list a.size hv) (Estimate.one _ hv)
    simp only [row,Nat.add_sub_cancel]
    rw [if_neg (by omega),if_neg (by omega),if_pos trivial]
    exact balance est.1 est.2 (by decide) (by decide)
  | pair n x Q hn lo hi =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have fr : Frame (R^4) k := a.frame.lower (by change k≤k+2; omega)
    have est := pair_bounds fr (full_list a.size) (Estimate.one _ a.input)
    simp only [row,Nat.add_sub_cancel]
    rw [if_neg (by omega),if_pos ⟨lo,hi⟩]
    exact balance est.1 est.2 (by decide) (by decide)
  | small n v Q hn hi =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have fr : Frame (R^4) k := a.frame.lower (by change k≤k+2; omega)
    have hv := Nat.le_trans (Nat.le_of_lt hi) (fr.width _ (by omega))
    have est := small_bounds fr (tail_list a.size hv) (Estimate.one _ hv)
    rw [at_test]
    simp only [zeroRow,if_pos hi]
    exact balance est.1 est.2 (by decide) (by decide)
  | mid n v Q hn lo hi =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have fr : Frame (R^4) k := a.frame.lower (by change k≤k+2; omega)
    change v+2 ≤ fibB (k+4) at hi
    have hv : v ≤ R^4 := Nat.le_trans (by omega) (fr.width (k+4) (by omega))
    have est := mid_bounds fr (tail_list a.size hv) (Estimate.one _ hv)
    rw [at_test]
    simp only [zeroRow]
    rw [if_neg (by omega),if_pos ⟨lo,hi⟩]
    exact balance est.1 est.2 (by decide) (by decide)
  | large n v Q hn lo hi =>
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have fr : Frame (R^4) k := a.frame.lower (by change k≤k+2; omega)
    change fibB (k+4)+1 ≤ v at lo
    change v+2 ≤ 2*fibB (k+4) at hi
    have hv : v ≤ R^4 := Nat.le_trans (show v ≤ 2*fibB (k+4) by omega) a.twice_width
    have est := large_bounds fr (tail_list a.size hv) (Estimate.one _ hv)
    have greater : fibB (k+4) = fibB (k+3)+fibB (k+2)+2 := rfl
    rw [at_test]
    simp only [zeroRow]
    rw [if_neg (by omega),if_neg (by omega),if_pos ⟨lo,hi⟩]
    exact balance est.1 est.2 (by decide) (by decide)

theorem gate_balance {R : Nat} {s : Queue} (g : Gate s)
    (a : Fits R s) (front : s.Q.headD 0 ≤ R^4) :
    Gap (err (R^4) s.Q.sum) (3*(row s).1+potential s.Q.sum) (terminal s.Q.sum) := by
  rcases s with ⟨n,A,x⟩
  obtain ⟨v,Q,he,hn,hv⟩ := g
  change 3 ≤ n at hn
  change 2*fibB (n+2) ≤ v at hv
  change Queue.mk n A x = ⟨n,v::Q,1⟩ at he
  cases he
  change v ≤ R^4 at front
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  change 2*fibB (k+4) ≤ v at hv
  have greater : fibB (k+4) = fibB (k+3)+fibB (k+2)+2 := rfl
  have fr : Frame (R^4) k := a.frame.lower (by change k≤k+2; omega)
  have est := gate_bounds fr (tail_list a.size front) (Estimate.one _ front)
  rw [at_test]
  simp only [zeroRow]
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos hv]
  exact last_balance est

private theorem carry {R : Nat} {s t : Queue} {E : List Nat}
    (w : Writes s E t) (a : Fits R t) : Fits R s := by
  induction w with
  | done => exact a
  | next step _ ih => exact (ih a).earlier step

theorem time_balance {R k : Nat} {s t : Queue} {E : List Nat}
    (w : Writes s E t) (v : Valid s) (g : Gate t)
    (a : Fits R t) (front : t.Q.headD 0 ≤ R^4) (fuel : E.length ≤ k) :
    Gap ((E.length+1)*err (R^4) t.Q.sum) (3*elapsed k s+potential s.Q.sum)
      (terminal t.Q.sum) := by
  induction w generalizing k with
  | done s =>
    obtain ⟨m,d,h,_,_⟩ := gate_time g v
    have initial := gate_balance g a front
    rw [h] at initial
    cases k <;> simp only [elapsed,h,List.length_nil,Nat.zero_add,Nat.one_mul] <;>
      exact initial
  | @next s u t A B step rest ih =>
    have pos := step.emission_bound.1
    rw [List.length_append] at fuel
    cases k with
    | zero => omega
    | succ k =>
      have later := ih (step.valid v) g a front (k:=k) (by omega)
      have early := step_balance step (carry rest a)
      have le := (Writes.next step rest).sum_monotone
      obtain ⟨m,h,_⟩ := step_time step v
      rw [h] at early
      change Gap _ (3*m+potential s.Q.sum) _ at early
      have path := ((early.widen (err_mono _ le)).shift (3*elapsed k u)).join later
      rw [elapsed,h]
      change Gap _ (3*(m+elapsed k u)+potential s.Q.sum) _
      rw [Nat.mul_add, Nat.add_comm (3*m), Nat.add_assoc]
      apply path.widen
      rw [Nat.add_comm,← Nat.succ_mul,List.length_append]
      exact Nat.mul_le_mul_right _ (by omega)

theorem elapsed_estimate {s : Queue} {E past : List Nat} {R : Nat}
    (w : Writes seed E s) (g : Gate s) (h : seed.Q ++ E = past ++ s.Q)
    (big : 2^100 ≤ R) (space : 20*fib (s.n+4)+100 ≤ R) (front : s.Q.headD 0 ≤ R) :
    Gap ((R^4)^3*(s.Q.sum+R^4))
      (3*(53561+elapsed (fib (s.n+4)) seed)) (terminal s.Q.sum) := by
  obtain ⟨e,path⟩ := w.weighted
  obtain ⟨ledger,_,len⟩ := path.terminal g h
  have wide : 512 ≤ R := by omega
  have le := in_fourth wide
  have a : Fits R s := by
    obtain ⟨_,_,eq,_,_⟩ := g
    have hx : s.x = 1 := congrArg Queue.x eq
    have f : fibB (s.n+1)+2=fib (s.n+4) := B_fib (s.n+1)
    exact ⟨wide,by unfold register; omega,by omega⟩
  have all := time_balance w valid_seed g a (by omega) (k:=fib (s.n+4)) (by omega)
  have started := (startup (M:=R^4) (X:=s.Q.sum) (by omega)).join all
  apply started.widen
  rw [Nat.add_comm,← Nat.succ_mul]
  exact cap (by omega) (by omega)

#print axioms step_balance
#print axioms elapsed_estimate
end Bell295.Clock
