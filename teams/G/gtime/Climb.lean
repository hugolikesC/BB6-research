import gtime.Prices
import gscore.Residues

/-!
Closed climb durations for the line 295 machine. The forward form covers
the zero case without defining a negative Fibonacci index. The periodicity
proof lifts an exact difference of Fibonacci sequences by a factor of two
at each doubling. The Newton identities give a separate route to many residues using
stride-six differences, with a cutoff for every power of two.
-/
namespace Bell295.Clock
open ExactSum
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem cassiniStep {n a b : Nat}
    (h : b*b+2*b = a*b+a*a+6*a+3+2*(n%2)) :
    (b+a+2)*(b+a+2)+2*(b+a+2) =
      b*(b+a+2)+b*b+6*b+3+2*((n+1)%2) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm b a]
  omega

/-- Cassini's identity after translating both consecutive Fibonacci
numbers by minus two. -/
theorem fibB_cassini (n : Nat) :
    fibB (n+1)*fibB (n+1)+2*fibB (n+1) =
      fibB n*fibB (n+1)+fibB n*fibB n+6*fibB n+3+2*(n%2) := by
  induction n with
  | zero => decide
  | succ n ih => exact cassiniStep ih

private theorem advance {n a b x : Nat}
    (c : b*b+2*b = a*b+a*a+6*a+3+2*(n%2))
    (h : x+(21+20*n)*(n%2) = 10*(a*a)+30*(a*b)+157*a+12*b+147+13*n) :
    let u := b+a+2
    let v := u+b+2
    x+50*u*u+152*u+57*b+224+(21+20*(n+2))*((n+2)%2) =
      10*(u*u)+30*(u*v)+157*u+12*v+147+13*(n+2) := by
  dsimp only
  rw [show (n+2)%2 = n%2 by omega]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm b a] at h ⊢
  omega

/-- A single identity for every climb, including level zero. -/
theorem climb_forward : ∀ n : Nat,
    climb n+(21+20*n)*(n%2) =
      10*(fibB n*fibB n)+30*(fibB n*fibB (n+1))+
      157*fibB n+12*fibB (n+1)+147+13*n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    rw [climb]
    exact advance (fibB_cassini n) (climb_forward n)

def climbCore (a b : Nat) := 40*(b*b)+30*(b*a)+229*b+12*a

/-- The closed form as an additive identity, with the odd-level debit
on the left so it cannot truncate in the natural numbers. -/
theorem climb_balance (n : Nat) (hn : 1 ≤ n) :
    climb n + (21+20*n)*(n%2) = climbCore (fibB (n-1)) (fibB n)+171+13*n := by
  cases n with
  | zero => omega
  | succ n =>
    have h := climb_forward (n+1)
    rw [show fibB (n+1+1) = fibB (n+1)+fibB n+2 by rfl] at h
    simp only [climbCore,Nat.add_sub_cancel,Nat.mul_add,Nat.add_mul] at h ⊢
    omega

/-- At an odd level subtract seven times the level from the full sum. -/
theorem climb_closed (n : Nat) (hn : 1 ≤ n) :
    let core := climbCore (fibB (n-1)) (fibB n)
    climb n = if n%2=0 then core+171+13*n else core+150-7*n := by
  have h := climb_balance n hn
  dsimp only
  split
  next even =>
    rw [even,Nat.mul_zero,Nat.add_zero] at h
    exact h
  next odd =>
    rw [show n%2=1 by omega,Nat.mul_one] at h
    omega

/-- A homogeneous recurrence, also satisfied by the difference sequence
in the proof of the periods. -/
private def Linear (f : Nat → Nat) := ∀ i, f (i+2) = f (i+1)+f i

private theorem parity {f : Nat → Nat} (r : Linear f) (n j : Nat) :
    f (n+3*j)%2 = f n%2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    let m := n+3*j
    have u := r m
    have v := r (m+1)
    rw [show m+1+1=m+2 by omega,show m+1+2=m+3 by omega] at v
    rw [show n+3*(j+1)=m+3 by omega]
    change f m%2 = f n%2 at ih
    omega

private theorem rise {f : Nat → Nat} (r : Linear f) (n : Nat) :
    f (n+6) = f n + 4*(f n+2*f (n+1)) := by
  have a := r n
  have b : f (n+3) = f (n+2)+f (n+1) := r (n+1)
  have c : f (n+4) = f (n+3)+f (n+2) := r (n+2)
  have d : f (n+5) = f (n+4)+f (n+3) := r (n+3)
  have e : f (n+6) = f (n+5)+f (n+4) := r (n+4)
  omega

private theorem linear_rise {f : Nat → Nat} (r : Linear f) :
    Linear (fun n => f n + 2*f (n+1)) := by
  intro n
  dsimp only
  have a := r n
  have b : f (n+3) = f (n+2)+f (n+1) := r (n+1)
  rw [show n+2+1=n+3 by omega,show n+1+1=n+2 by omega]
  omega

private theorem translated : Linear (fun j => fibB j+2) := by
  intro j
  dsimp only
  rw [fibB]
  omega

private def coeff6 : Nat → Nat → Nat
  | 0 => fun n => fibB n + 2
  | j+1 => fun n => coeff6 j n + 2*coeff6 j (n+1)

private theorem linear_coeff (j : Nat) : Linear (coeff6 j) := by
  induction j with
  | zero => exact translated
  | succ j ih => exact linear_rise ih

/-- Natural stride-six differences, carrying both the additive
recurrence and a lower bound on divisibility at each order. -/
structure Newton6 where
  term : Nat → Nat → Nat
  step : ∀ j n, term j (n+6) = term j n + term (j+1) n
  bound : ∀ j n, 4^j ∣ term j n

private theorem sum_dvd {m u v : Nat} (a : m ∣ u) (b : m ∣ v) : m ∣ u+v := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨x+y,(Nat.mul_add _ _ _).symm⟩

private theorem prod_dvd {m n u v : Nat} (a : m ∣ u) (b : n ∣ v) : m*n ∣ u*v := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨x*y,by rw [Nat.mul_assoc m,Nat.mul_left_comm x n y,← Nat.mul_assoc m n]⟩

private theorem vanishes {u j m : Nat} (h : 4^j ∣ u) (lo : m ≤ 2*j) :
    u % 2^m = 0 := by
  obtain ⟨d,rfl⟩ := h
  apply Nat.mod_eq_zero_of_dvd
  refine ⟨2^(2*j-m)*d,?_⟩
  change (2^2)^j*d = 2^m*(2^(2*j-m)*d)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le lo,Nat.pow_mul]

namespace Newton6

def shift (A : Newton6) (d : Nat) : Newton6 where
  term j n := A.term j (n+d)
  step j n := by
    rw [show n+6+d=n+d+6 by omega,A.step]
  bound j n := A.bound j (n+d)

def add (A B : Newton6) : Newton6 where
  term j n := A.term j n+B.term j n
  step j n := by
    rw [A.step,B.step]
    omega
  bound j n := sum_dvd (A.bound j n) (B.bound j n)

def scale (A : Newton6) (a : Nat) : Newton6 where
  term j n := a*A.term j n
  step j n := by rw [A.step,Nat.mul_add]
  bound j n := by
    obtain ⟨d,h⟩ := A.bound j n
    exact ⟨a*d,by rw [h,Nat.mul_left_comm]⟩

/- Discrete product rule. At each difference, advance one factor's
order by one. A difference on the first factor shifts the other by six. -/
private def pair (A B : Newton6) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0,a,b,n,m => A.term a n*B.term b m
  | j+1,a,b,n,m => pair A B j (a+1) b n (m+6) + pair A B j a (b+1) n m

private theorem pair_step (A B : Newton6) (j : Nat) : ∀ a b n m,
    pair A B j a b (n+6) (m+6) = pair A B j a b n m + pair A B (j+1) a b n m := by
  induction j with
  | zero =>
    intro a b n m
    simp only [pair]
    rw [A.step,B.step]
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  | succ j ih =>
    intro a b n m
    have x := ih (a+1) b n (m+6)
    have y := ih a (b+1) n m
    simp only [pair] at x y ⊢
    omega

private theorem pair_bound (A B : Newton6) (j : Nat) : ∀ a b n m,
    4^(j+a+b) ∣ pair A B j a b n m := by
  induction j with
  | zero =>
    intro a b n m
    rw [Nat.zero_add,Nat.pow_add]
    exact prod_dvd (A.bound a n) (B.bound b m)
  | succ j ih =>
    intro a b n m
    rw [pair]
    apply sum_dvd
    · rw [show j+1+a+b=j+(a+1)+b by omega]
      exact ih (a+1) b n (m+6)
    · rw [show j+1+a+b=j+a+(b+1) by omega]
      exact ih a (b+1) n m

def mul (A B : Newton6) : Newton6 where
  term j n := pair A B j 0 0 n n
  step j n := pair_step A B j 0 0 n n
  bound j n := pair_bound A B j 0 0 n n

theorem mul_zero (A B : Newton6) (n : Nat) :
    (A.mul B).term 0 n = A.term 0 n * B.term 0 n := rfl

theorem mod_eq_zero (A : Newton6) (m j n : Nat) (lo : m ≤ 2*j) :
    A.term j n % 2^m = 0 := vanishes (A.bound j n) lo

end Newton6

/-- At order zero use the original `fibB`. All higher differences
agree with those of the homogeneous sequence `fibB + 2`. -/
def fibBNewton : Nat → Nat → Nat
  | 0 => fibB
  | j+1 => fun n => 4^(j+1) * coeff6 (j+1) n

theorem fibBNewton_zero (n : Nat) : fibBNewton 0 n = fibB n := rfl

theorem fibBNewton_succ : ∀ j n,
    fibBNewton j (n+6) = fibBNewton j n + fibBNewton (j+1) n
  | 0,n => by
    change fibB (n+6) = fibB n + 4*(fibB n+2+2*(fibB (n+1)+2))
    have h : fibB (n+6)+2 = fibB n+2 + 4*(fibB n+2+2*(fibB (n+1)+2)) :=
      rise translated n
    omega
  | j+1,n => by
    change 4^(j+1)*coeff6 (j+1) (n+6) =
      4^(j+1)*coeff6 (j+1) n + 4^(j+1+1)*(coeff6 (j+1) n + 2*coeff6 (j+1) (n+1))
    rw [rise (linear_coeff (j+1)) n,Nat.mul_add,Nat.pow_succ 4 (j+1),Nat.mul_assoc]

theorem fibBNewton_divides : ∀ j n, 4^j ∣ fibBNewton j n
  | 0,n => ⟨fibB n,(Nat.one_mul _).symm⟩
  | j+1,n => ⟨coeff6 (j+1) n,rfl⟩

def fibBSeries : Newton6 := ⟨fibBNewton,fibBNewton_succ,fibBNewton_divides⟩

theorem fibBNewton_mod (m j n : Nat) (lo : m ≤ 2*j) :
    fibBNewton j n % 2^m = 0 := fibBSeries.mod_eq_zero m j n lo

private def climbPoly : Newton6 :=
  let A := fibBSeries
  let B := A.shift 1
  ((((A.mul A).scale 10).add ((A.mul B).scale 30)).add (A.scale 157)).add (B.scale 12)

private theorem climb_poly (n : Nat) :
    climb n+(21+20*n)*(n%2) = climbPoly.term 0 n+147+13*n :=
  climb_forward n

private theorem climb_up_six (n : Nat) : climb n ≤ climb (n+6) := by
  have up (m : Nat) : climb m ≤ climb (m+2) := by
    rw [climb]
    omega
  exact Nat.le_trans (up n) (Nat.le_trans (up (n+2)) (up (n+4)))

private theorem climb_second (n : Nat) :
    climb (n+12)+climb n = climb (n+6)+climb (n+6)+climbPoly.term 2 n := by
  have a := climb_poly n
  have b := climb_poly (n+6)
  have c := climb_poly (n+12)
  rw [show (n+6)%2=n%2 by omega] at b
  rw [show (n+12)%2=n%2 by omega] at c
  simp only [Nat.add_mul,Nat.mul_add] at a b c
  have x : climbPoly.term 0 (n+6) = climbPoly.term 0 n + climbPoly.term 1 n :=
    climbPoly.step 0 n
  have y : climbPoly.term 0 (n+12) = climbPoly.term 0 (n+6) + climbPoly.term 1 (n+6) :=
    climbPoly.step 0 (n+6)
  have z : climbPoly.term 1 (n+6) = climbPoly.term 1 n + climbPoly.term 2 n :=
    climbPoly.step 1 n
  omega

/-- Stride-six differences of the exact climb duration. Along each
residue the parity-dependent part is affine, so from order two onward
the differences come entirely from the polynomial in consecutive `fibB`. -/
def climbNewton : Nat → Nat → Nat
  | 0 => climb
  | 1 => fun n => climb (n+6) - climb n
  | j+2 => fun n => climbPoly.term (j+2) n

theorem climbNewton_zero (n : Nat) : climbNewton 0 n = climb n := rfl

theorem climbNewton_succ : ∀ j n,
    climbNewton j (n+6) = climbNewton j n + climbNewton (j+1) n
  | 0,n => by
    change climb (n+6) = climb n + (climb (n+6)-climb n)
    exact (Nat.add_sub_of_le (climb_up_six n)).symm
  | 1,n => by
    change climb (n+12)-climb (n+6) = climb (n+6)-climb n+climbPoly.term 2 n
    have a := climb_up_six n
    have b := climb_second n
    omega
  | j+2,n => climbPoly.step (j+2) n

theorem climbNewton_divides (j n : Nat) (hi : 2 ≤ j) : 4^j ∣ climbNewton j n := by
  rw [show j=j-2+2 by omega]
  exact climbPoly.bound (j-2+2) n

theorem climbNewton_mod (m j n : Nat) (hi : 2 ≤ j) (lo : m ≤ 2*j) :
    climbNewton j n % 2^m = 0 := vanishes (climbNewton_divides j n hi) lo

namespace Newton6

/-- Pascal's recurrence for ordinary binomial coefficients. -/
def binom : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | q+1,j+1 => binom q (j+1) + binom q j

/-- The first `d` terms of a Newton expansion at offset `q`. -/
def eval (a : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => eval a q d + binom q d*a d

private theorem eval_succ (a : Nat → Nat) (q d : Nat) :
    eval a q (d+1) = eval a q d + binom q d*a d := rfl

private theorem origin (a : Nat → Nat) (d : Nat) :
    eval a 0 (d+1) = a 0 := by
  induction d with
  | zero => simp [eval,binom]
  | succ d ih =>
    rw [eval_succ a 0 (d+1),ih]
    simp [binom]

private theorem pascal (a : Nat → Nat) (q d : Nat) :
    eval a (q+1) (d+1) = eval a q (d+1) + eval (fun i => a (i+1)) q d := by
  induction d with
  | zero => simp [eval,binom]
  | succ d ih =>
    rw [eval_succ a (q+1) (d+1),ih,eval_succ a q (d+1),eval_succ (fun i => a (i+1)) q d,
      binom,Nat.add_mul]
    omega

/-- The lower orders alone determine all offsets if the tail vanishes.
In the induction, decreasing the width raises the initial order by one. -/
theorem interpolate (F : Nat → Nat → Nat) (m d n q : Nat)
    (step : ∀ j x, F j (x+6) = F j x + F (j+1) x)
    (cut : ∀ j x, d ≤ j → F j x % m = 0) :
    F 0 (n+6*q) % m = eval (fun i => F i n) q d % m := by
  have empty (j r : Nat) (lo : d ≤ j) :
      EqM m (eval (fun i => F (j+i) n) r 0) (F j (n+6*r)) := by
    simp [EqM,eval,cut j (n+6*r) lo]
  have allOrders : ∀ r t j, d ≤ j+t →
      EqM m (eval (fun i => F (j+i) n) r t) (F j (n+6*r)) := by
    intro r
    induction r with
    | zero =>
      intro t j lo
      cases t with
      | zero => exact empty j 0 lo
      | succ t => simp only [EqM,origin,Nat.mul_zero,Nat.add_zero]
    | succ r ih =>
      intro t j lo
      cases t with
      | zero => exact empty j (r+1) lo
      | succ t =>
        have a := (ih (t+1) j lo).add (ih t (j+1) (by omega))
        rw [← step j (n+6*r)] at a
        rw [pascal,show n+6*(r+1)=n+6*r+6 by omega,
          show (fun i => F (j+(i+1)) n) = (fun i => F (j+1+i) n) by
            funext i
            rw [show j+(i+1)=j+1+i by omega]]
        exact a
  have h := allOrders q d 0 (by omega)
  simp only [Nat.zero_add] at h
  exact h.symm

end Newton6

theorem fibB_interpolate (n q m d : Nat) (lo : m ≤ 2*d) :
    fibB (n+6*q) % 2^m = Newton6.eval (fun j => fibBNewton j n) q d % 2^m :=
  Newton6.interpolate fibBNewton (2^m) d n q fibBNewton_succ
    (fun j x h => fibBNewton_mod m j x (by omega))

theorem climb_interpolate (n q m d : Nat) (hi : 2 ≤ d) (lo : m ≤ 2*d) :
    climb (n+6*q) % 2^m = Newton6.eval (fun j => climbNewton j n) q d % 2^m :=
  Newton6.interpolate climbNewton (2^m) d n q climbNewton_succ
    (fun j x h => climbNewton_mod m j x (by omega) (by omega))

private theorem doubled {f : Nat → Nat} (r : Linear f) (k : Nat) :
    ∃ d : Nat → Nat, Linear d ∧
      ∀ n, f (n+6*2^k) = f n + 2^(k+2)*d n := by
  induction k with
  | zero =>
    exact ⟨fun n => f n + 2*f (n+1),linear_rise r,rise r⟩
  | succ k ih =>
    obtain ⟨d,lin,eq⟩ := ih
    let u := 6*2^k
    let e := fun n => (d n+d (n+u))/2
    have half (n : Nat) : 2*e n = d n+d (n+u) := by
      have p := parity lin n (2*2^k)
      rw [show n+3*(2*2^k)=n+u by unfold u; omega] at p
      unfold e
      omega
    refine ⟨e,?_,?_⟩
    · intro n
      have d₀ := lin n
      have d₁ := lin (n+u)
      rw [show n+u+2=n+2+u by omega,show n+u+1=n+1+u by omega] at d₁
      have a := half n
      have b := half (n+1)
      have c := half (n+2)
      omega
    · intro n
      have a : 6*2^(k+1) = u+u := by unfold u; rw [Nat.pow_succ]; omega
      have b : 2^(k+1+2) = 2^(k+2)*2 := Nat.pow_succ _ _
      rw [a,← Nat.add_assoc,eq (n+u),eq n,b,Nat.mul_assoc,half n,
        Nat.mul_add,Nat.add_assoc]

private theorem plus_multiple (m n a : Nat) : EqM m (n+m*a) n := by
  have z : (m*a)%m=0 := Nat.mod_eq_zero_of_dvd ⟨a,rfl⟩
  unfold EqM
  rw [Nat.add_mod,z,Nat.add_zero,Nat.mod_mod]

theorem fibB_period (n k : Nat) :
    fibB (n+6*2^k) % 2^(k+2) = fibB n % 2^(k+2) := by
  obtain ⟨d,_,eq⟩ := doubled translated k
  have h : fibB (n+6*2^k)+2 = fibB n+2+2^(k+2)*d n := eq n
  have same : fibB (n+6*2^k) = fibB n+2^(k+2)*d n := by omega
  rw [same]
  exact plus_multiple _ _ _

/-- The half-period changes the duration by exactly half the modulus.
Only the affine part of the closed formula contributes to this shift. -/
theorem climb_half_period (n k : Nat) :
    EqM (2^(k+2)) (climb (n+6*2^k)) (climb n+2^(k+1)) := by
  let m := 2^(k+2)
  let j := n+6*2^k
  have a : EqM m (fibB j) (fibB n) := fibB_period n k
  have b : EqM m (fibB (j+1)) (fibB (n+1)) := by
    rw [show j+1=n+1+6*2^k by unfold j; omega]
    exact fibB_period (n+1) k
  have c : EqM m (20*j) (20*n) := by
    rw [show 20*j=20*n+m*30 by unfold j m; rw [Nat.pow_add 2 k 2]; omega]
    exact plus_multiple _ _ _
  have l : EqM m (13*j) (13*n+2^(k+1)) := by
    rw [show 13*j=13*n+2^(k+1)+m*19 by
      unfold j m
      rw [Nat.pow_add 2 k 1,Nat.pow_add 2 k 2]
      omega]
    exact plus_multiple _ _ _
  have p : EqM m (j%2) (n%2) := by
    rw [show j%2=n%2 by unfold j; omega]
    exact EqM.self _ _
  have h := (((((EqM.self m 10).mul (a.mul a)).add ((EqM.self m 30).mul (a.mul b))).add
    ((EqM.self m 157).mul a)).add ((EqM.self m 12).mul b)).add (EqM.self m 147)
  have s := h.add l
  rw [← climb_forward j,← Nat.add_assoc _ (13*n) (2^(k+1)),← climb_forward n,
    show climb n+(21+20*n)*(n%2)+2^(k+1)=climb n+2^(k+1)+(21+20*n)*(n%2) by omega] at s
  have t := ((EqM.self m 21).add c).mul p
  exact (((EqM.self m (climb j)).add t.symm).trans s).cancel (Nat.pow_pos (by decide))

theorem climb_period (n k : Nat) :
    climb (n+12*2^k) % 2^(k+2) = climb n % 2^(k+2) := by
  rw [show n+12*2^k=n+6*2^k+6*2^k by omega]
  have a := (climb_half_period n k).add (EqM.self (2^(k+2)) (2^(k+1)))
  have b := (climb_half_period (n+6*2^k) k).trans a
  rw [Nat.add_assoc (climb n),show 2^(k+1)+2^(k+1)=2^(k+2)*1 by
    rw [Nat.pow_add 2 k 1,Nat.pow_add 2 k 2]
    omega] at b
  exact b.trans (plus_multiple _ _ _)

theorem climb_mod4 (n : Nat) : climb (n+12)%4 = climb n%4 :=
  climb_period n 0

#print axioms climb_closed
#print axioms fibBNewton_succ
#print axioms fibBNewton_mod
#print axioms climbNewton_succ
#print axioms climbNewton_mod
#print axioms fibB_interpolate
#print axioms climb_interpolate
#print axioms fibB_period
#print axioms climb_period
end Bell295.Clock
