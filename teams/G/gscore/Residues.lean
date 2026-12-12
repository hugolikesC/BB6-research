import reader.Control295

/-! Elementary modular arithmetic and logarithmic Fibonacci evaluation.
All identities concern natural numbers, including the complements. -/
namespace Bell295.ExactSum
set_option autoImplicit false
set_option maxHeartbeats 1200000

def EqM (m a b : Nat) : Prop := a % m = b % m

theorem EqM.self (m a : Nat) : EqM m a a := rfl
theorem EqM.symm {m a b : Nat} (h : EqM m a b) : EqM m b a := Eq.symm h
theorem EqM.trans {m a b c : Nat} (h : EqM m a b) (k : EqM m b c) :
    EqM m a c := Eq.trans h k
theorem EqM.reduce {m a b : Nat} (h : EqM m a b) : EqM m (a%m) b := by
  unfold EqM at *
  rw [Nat.mod_mod]
  exact h

theorem EqM.add {m a b c d : Nat} (h : EqM m a b) (k : EqM m c d) :
    EqM m (a+c) (b+d) := by
  unfold EqM at *
  calc
    _ = (a%m + c%m)%m := Nat.add_mod _ _ _
    _ = (b%m + d%m)%m := by rw [h,k]
    _ = _ := (Nat.add_mod _ _ _).symm

theorem EqM.mul {m a b c d : Nat} (h : EqM m a b) (k : EqM m c d) :
    EqM m (a*c) (b*d) := by
  unfold EqM at *
  calc
    _ = (a%m * (c%m))%m := Nat.mul_mod _ _ _
    _ = (b%m * (d%m))%m := by rw [h,k]
    _ = _ := (Nat.mul_mod _ _ _).symm

theorem EqM.cut {m a b c d e : Nat} (h : EqM m a b) (k : EqM m c d)
    (pos : 0<m) (sum : e+d=b) : EqM m (a+(m-c%m)) e := by
  have h' := (EqM.self m d).reduce
  have one : EqM m a (e+d%m) := by
    subst b
    exact h.trans ((EqM.self m e).add h'.symm)
  have u := one.add (EqM.self m (m-c%m))
  have le := Nat.mod_lt d pos
  have eql : e+d%m+(m-c%m) = e+m := by
    unfold EqM at k
    rw [k]
    omega
  rw [eql] at u
  exact u.trans (show EqM m (e+m) e by simp [EqM])

theorem EqM.cancel {m a b c : Nat} (h : EqM m (a+c) (b+c)) (pos : 0<m) :
    EqM m a b := by
  have x := (EqM.self m (a+c)).cut (EqM.self m c) pos (e:=a) rfl
  have y := h.cut (EqM.self m c) pos (e:=b) rfl
  exact x.symm.trans y

theorem EqM.shift (r e : Nat) : EqM (2^r) (if e<r then 2^e else 0) (2^e) := by
  split
  · rfl
  next ge =>
    have dv : (2:Nat)^r ∣ 2^e := by
      refine ⟨2^(e-r),?_⟩
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : r ≤ e)]
    unfold EqM
    rw [Nat.zero_mod,Nat.mod_eq_zero_of_dvd dv]

private theorem next_fib (n : Nat) : fib (n+2) = fib (n+1) + fib n := rfl

private theorem fib_plus (i j : Nat) :
    fib (i+j+1) = fib (i+1)*fib (j+1) + fib i*fib j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rcases j with _|_|j
    · simp [fib]
    · change fib (i+2) = fib (i+1)*1 + fib i*1
      rw [fib,Nat.mul_one,Nat.mul_one]
    · have a := ih j (by omega)
      have b := ih (j+1) (by omega)
      change fib (i+j+1+2) = fib (i+1)*fib (j+1+2)+fib i*fib (j+2)
      rw [←Nat.add_assoc i j 1] at b
      rw [next_fib (i+j+1),b,a,next_fib (j+1),next_fib j]
      simp only [Nat.mul_add]
      omega

private theorem double_pair (i : Nat) :
    fib (2*i+1) = fib i*fib i + fib (i+1)*fib (i+1) ∧
    fib (2*i+2) = fib (i+1)*(fib i+fib i+fib (i+1)) := by
  have h := fib_plus i i
  have k := fib_plus i (i+1)
  rw [←Nat.add_assoc i i 1,next_fib i] at k
  change fib (i+i+2) = _ at k
  rw [Nat.mul_add,Nat.mul_comm (fib i) (fib (i+1))] at k
  rw [show 2*i=i+i by omega,Nat.mul_add,Nat.mul_add]
  omega

/-- Pair F_n,F_(n+1) modulo m. Both odd and even updates use additions. -/
def fibPair (m : Nat) : Nat → Nat → Nat × Nat
| 0,_ => (0,1)
| f+1,n =>
  if n=0 then (0,1) else
    let (a,b) := fibPair m f ((n-1)/2)
    let u := (a*a+b*b)%m
    let v := (b*(a+a+b))%m
    if n%2=1 then (u,v) else (v,(u+v)%m)

theorem fibPair_ok (m f n : Nat) (hn : n < 2^f) :
    EqM m (fibPair m f n).1 (fib n) ∧ EqM m (fibPair m f n).2 (fib (n+1)) := by
  induction f generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hn
    obtain rfl : n=0 := by omega
    exact ⟨rfl,rfl⟩
  | succ f ih =>
    rw [Nat.pow_succ] at hn
    by_cases zero : n=0
    · subst n
      rw [fibPair,if_pos rfl]
      exact ⟨rfl,rfl⟩
    let j := (n-1)/2
    obtain ⟨a,b⟩ := ih j (by unfold j; omega)
    have u := ((a.mul a).add (b.mul b)).reduce
    have v := (b.mul ((a.add a).add b)).reduce
    have ⟨h,k⟩ := double_pair j
    rw [← h] at u
    rw [← k] at v
    rw [fibPair,if_neg zero]
    dsimp only
    split
    next odd =>
      have e : 2*j+1=n := by unfold j; omega
      rw [e] at u
      rw [show 2*j+2=n+1 by omega] at v
      exact ⟨u,v⟩
    next even =>
      have e : 2*j+2=n := by unfold j; omega
      have next := (u.add v).reduce
      rw [Nat.add_comm (fib (2*j+1)),← next_fib (2*j+1),
          show 2*j+1+2=n+1 by omega] at next
      rw [e] at v
      exact ⟨v,next⟩

#print axioms fibPair_ok
end Bell295.ExactSum
