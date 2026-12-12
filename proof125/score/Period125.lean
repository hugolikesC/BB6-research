import gscore.Residues

/-!
The factor 3·2^r is a period of Fibonacci numbers modulo 2^(r+1).
The proof only uses the three-step addition identity. This allows the
kernel to evaluate a reduced 3,073-bit index in the numerical certificate.
-/
namespace Bell295.Low125
open Bell295.ExactSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem fib3 (n : Nat) : fib (n+3) = fib n + 2*fib (n+1) := by
  have a : fib (n+2)=fib (n+1)+fib n := rfl
  have b : fib (n+3)=fib (n+2)+fib (n+1) := rfl
  omega

private theorem stride {P M : Nat}
    (step : ∀ n, ∃ y, fib (n+P) = fib n + M*y)
    {n z : Nat} (seed : fib (n+P)=fib n+M*z) (j : Nat) :
    ∃ u, fib (n+3*j+P)=fib (n+3*j)+M*(z+2*u) := by
  induction j with
  | zero =>
    refine ⟨0,?_⟩
    simp only [Nat.mul_zero,Nat.add_zero,seed]
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨y,hy⟩ := step (n+3*j+1)
    refine ⟨u+y,?_⟩
    rw [show n+3*(j+1)+P=n+3*j+P+3 by omega,
      show n+3*(j+1)=n+3*j+3 by omega,
      fib3 (n+3*j+P),fib3 (n+3*j),hu,show n+3*j+P+1=n+3*j+1+P by omega,hy]
    simp only [Nat.mul_add,Nat.mul_left_comm M 2]
    omega

theorem fib_period (r n : Nat) :
    ∃ z, fib (n+3*2^r)=fib n+2^(r+1)*z := by
  induction r generalizing n with
  | zero =>
    refine ⟨fib (n+1),?_⟩
    rw [Nat.pow_zero,Nat.mul_one,fib3]
  | succ r ih =>
    obtain ⟨z,hz⟩ := ih n
    obtain ⟨u,hu⟩ := stride ih hz (2^r)
    refine ⟨z+u,?_⟩
    have next : 3*2^(r+1) = 3*2^r+3*2^r := by
      rw [Nat.pow_succ]
      omega
    rw [next,← Nat.add_assoc n,hu,hz,Nat.pow_succ 2 (r+1)]
    rw [Nat.mul_assoc (2^(r+1)) 2, Nat.mul_left_comm (2^(r+1)) 2,
      Nat.mul_add (2^(r+1)) z (2*u),Nat.mul_left_comm (2^(r+1)) 2,
      Nat.mul_add (2^(r+1)) z u]
    omega

private theorem repeat_period (r n m : Nat) :
    EqM (2^(r+1)) (fib n) (fib (n+3*2^r*m)) := by
  induction m with
  | zero => simp [EqM]
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    obtain ⟨z,hz⟩ := fib_period r (n+3*2^r*m)
    rw [hz]
    exact ih.trans (by simp [EqM])

theorem fib_pair_reduce (r n : Nat) :
    EqM (2^(r+1)) (fib (n%(3*2^r))) (fib n) ∧
    EqM (2^(r+1)) (fib (n%(3*2^r)+1)) (fib (n+1)) := by
  let p := 3*2^r
  have h := repeat_period r (n%p) (n/p)
  have g := repeat_period r (n%p+1) (n/p)
  have eq : n%p+3*2^r*(n/p)=n := Nat.mod_add_div n p
  rw [eq] at h
  rw [show n%p+1+3*2^r*(n/p)=n+1 by omega] at g
  exact ⟨h,g⟩

#print axioms fib_pair_reduce
end Bell295.Low125
