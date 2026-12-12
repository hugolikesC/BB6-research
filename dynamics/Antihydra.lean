import Std

/-!
Antihydra. Lean 4.19.0, standard library only.
Two infinite half-tapes meet at a cut. The orientation records which of
the two cells adjacent to the cut is scanned. Halting is absorbing.
-/
namespace Antihydra

inductive Q where
  | A | B | C | D | E | F | Z
  deriving DecidableEq, Repr
open Q

abbrev Tape := Nat → Bool

def zero : Tape := fun _ => false
def push (v : Bool) (s : Tape) : Tape
  | 0 => v
  | n+1 => s n

def pop (s : Tape) : Tape := fun n => s (n+1)
def ones : Nat → Tape → Tape
  | 0, s => s
  | n+1, s => push true (ones n s)

@[simp] theorem hd_push (v : Bool) (s : Tape) : (push v s) 0 = v := rfl
@[simp] theorem pop_push (v : Bool) (s : Tape) : pop (push v s) = s := rfl
@[simp] theorem hd_zero : zero 0 = false := rfl
@[simp] theorem pop_zero : pop zero = zero := rfl
@[simp] theorem zero_zero : push false zero = zero := by
  funext n
  cases n <;> rfl

theorem ones_add (i j : Nat) (s : Tape) : ones (i+j) s = ones i (ones j s) := by
  induction i with
  | zero => simp [ones]
  | succ i ih => rw [Nat.succ_add, ones, ih, ones]

theorem one_more (i : Nat) (s : Tape) : ones i (push true s) = ones (i+1) s := by
  exact (ones_add i 1 s).symm

inductive Cfg where
  | L (q : Q) (l r : Tape) -- scans l 0
  | R (q : Q) (l r : Tape) -- scans r 0
open Cfg

def state : Cfg → Q
  | L q _ _ | R q _ _ => q

-- l and r exclude the scanned cell. F0 chosen as 1RZ.
def act (l r : Tape) : Q → Bool → Cfg
  | A, false => R B (push true l) r
  | A, true  => R A (push true l) r
  | B, false => L C l (push false r)
  | B, true  => L E l (push true r)
  | C, false => L D l (push true r)
  | C, true  => L C l (push true r)
  | D, false => L A l (push true r)
  | D, true  => L B l (push false r)
  | E, false => L F l (push true r)
  | E, true  => R E (push true l) r
  | F, false => R Z (push true l) r
  | F, true  => R A (push false l) r
  | Z, v     => R Z l (push v r)

def step : Cfg → Cfg
  | L Z l r => L Z l r
  | R Z l r => R Z l r
  | L q l r => act (pop l) r q (l 0)
  | R q l r => act l (pop r) q (r 0)

def run : Nat → Cfg → Cfg
  | 0, c => c
  | n+1, c => run n (step c)

theorem concat (i j : Nat) (c : Cfg) : run (i+j) c = run j (run i c) := by
  induction i generalizing c with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add, run, ih]; rfl

theorem stuck (t : Nat) {c : Cfg} (h : state c = Z) : run t c = c := by
  have hs : step c = c := by
    cases c with
    | L q l r => cases q <;> simp_all [state, step]
    | R q l r => cases q <;> simp_all [state, step]
  induction t with
  | zero => rfl
  | succ t ih => rw [run, hs, ih]

theorem no_early {t : Nat} {c : Cfg} (h : state (run t c) ≠ Z)
    (u : Nat) (hu : u ≤ t) : state (run u c) ≠ Z := by
  intro contradiction
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hu
  apply h
  rw [hv, concat, stuck v contradiction]
  exact contradiction

theorem sweepA (t : Nat) (l r : Tape) :
    run t (R A l (ones t r)) = R A (ones t l) r := by
  induction t generalizing l with
  | zero => rfl
  | succ t ih =>
    rw [run, ones]
    change run t (R A (push true l) (ones t r)) = _
    rw [ih, one_more]

theorem sweepE (t : Nat) (l r : Tape) :
    run t (R E l (ones t r)) = R E (ones t l) r := by
  induction t generalizing l with
  | zero => rfl
  | succ t ih =>
    rw [run, ones]
    change run t (R E (push true l) (ones t r)) = _
    rw [ih, one_more]

theorem sweepC (t : Nat) (l r : Tape) :
    run t (L C (ones t l) r) = L C l (ones t r) := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    rw [run, ones]
    change run t (L C (ones t l) (push true r)) = _
    rw [ih, one_more]

def base (a : Nat) : Tape := push false (ones a zero)
def P (a b t : Nat) : Cfg := R E (ones b (base a)) (push false (ones t zero))

def blank : Cfg := R A zero zero
theorem startup : run 11 blank = P 0 4 0 := by
  simp [blank, run, step, act, P, ones, base]

theorem bridge (t : Nat) (l : Tape) :
    run (2*t+9) (R E (ones 2 l) (push false (ones t zero))) =
    L B l (push false (ones (t+3) zero)) := by
  have t1 : run 2 (R E (ones 2 l) (push false (ones t zero))) =
      R A (push false (push true l)) (ones (t+1) zero) := rfl
  have t2 : run 2 (R A (ones (t+1) (push false (push true l))) zero) =
      L C (ones (t+2) (push false (push true l))) zero := by
    simp [run, step, act, ones]
  rw [show 2*t+9 = 2+(t+1)+2+(t+2)+2 by omega]
  rw [concat _ 2, concat _ (t+2), concat (2+(t+1)) 2, concat 2 (t+1), t1, sweepA, t2, sweepC]
  rfl

theorem strip (a b t : Nat) :
    run (2*t+12) (P a (b+4) t) = P a (b+2) (t+3) := by
  rw [show 2*t+12 = 2*t+9+3 by omega, concat]
  unfold P
  rw [show b+4 = 2+(b+2) by omega, ones_add, bridge]
  rfl

theorem strip_all (a b k : Nat) :
    run (3*(k*k)+9*k) (P a (b+2*k+2) 0) = P a (b+2) (3*k) := by
  induction k generalizing b with
  | zero => simp [run]
  | succ k ih =>
    rw [show 3*(k.succ*k.succ)+9*k.succ = (3*(k*k)+9*k)+(2*(3*k)+12) by
          simp only [Nat.succ_mul, Nat.mul_succ]
          omega, concat]
    rw [show b+2*k.succ+2 = (b+2)+2*k+2 by omega, ih]
    rw [show b+2+2 = b+4 by omega, strip, show 3*k.succ = 3*k+3 by omega]


theorem even_tail (a t : Nat) :
    run (3*t+2*a+26) (P a 2 t) = P (a+2) (t+5) 0 := by
  have t1 : run 1 (L B (base a) (push false (ones (t+3) zero))) =
      L C (ones a zero) (push false (push false (ones (t+3) zero))) := rfl
  have t2 : run 5 (L C zero (ones a (push false (push false (ones (t+3) zero))))) =
      R E (push true zero) (ones (a+2) (push false (push false (ones (t+3) zero)))) := rfl
  have t3 : run 6 (R E (ones (a+3) zero) (push false (push false (ones (t+3) zero)))) =
      R E (ones 2 (base (a+2))) (ones (t+3) zero) := rfl
  rw [show 3*t+2*a+26 = 2*t+9+1+a+5+(a+2)+6+(t+3) by omega]
  rw [concat _ (t+3), concat _ 6, concat _ (a+2), concat (2*t+9+1+a) 5, concat (2*t+9+1) a, concat (2*t+9) 1]
  unfold P
  rw [bridge, t1, sweepC, t2, sweepE, one_more, t3, sweepE, ← ones_add]
  rw [show t+3+2 = t+5 by omega]
  simp [ones]

def prehalt (t : Nat) : Cfg := L F zero (ones 2 (push false (ones (t+3) zero)))
theorem odd_bridge (a t : Nat) :
    run (2*t+11) (P a 3 t) =
      L F (ones a zero) (ones 2 (push false (ones (t+3) zero))) := by
  rw [show 2*t+11 = 2*t+9+2 by omega, concat]
  change run 2 (run (2*t+9) (R E (ones 2 (ones 1 (base a))) (push false (ones t zero)))) = _
  rw [bridge]
  rfl

theorem odd_tail (a t : Nat) :
    run (3*t+20) (P (a+1) 3 t) = P a (t+6) 0 := by
  have t1 : run 6 (L F (ones (a+1) zero) (ones 2 (push false (ones (t+3) zero)))) =
      R E (ones 3 (base a)) (ones (t+3) zero) := rfl
  rw [show 3*t+20 = 2*t+11+6+(t+3) by omega, concat _ (t+3), concat _ 6]
  rw [odd_bridge, t1, sweepE, ← ones_add]
  simp [P, ones]

theorem even_round (a k : Nat) :
    run (3*(k*k)+18*k+2*a+26) (P a (2*k+2) 0) = P (a+2) (3*k+5) 0 := by
  rw [show 3*(k*k)+18*k+2*a+26 = (3*(k*k)+9*k)+(3*(3*k)+2*a+26) by omega, concat]
  rw [show 2*k+2 = 0+2*k+2 by omega, strip_all, even_tail]

theorem odd_round (a k : Nat) :
    run (3*(k*k)+18*k+20) (P (a+1) (2*k+3) 0) = P a (3*k+6) 0 := by
  rw [show 3*(k*k)+18*k+20 = (3*(k*k)+9*k)+(3*(3*k)+20) by omega, concat]
  rw [show 2*k+3 = 1+2*k+2 by omega, strip_all, odd_tail]

theorem final_round (k : Nat) :
    run (3*(k*k)+15*k+11) (P 0 (2*k+3) 0) = prehalt (3*k) := by
  rw [show 3*(k*k)+15*k+11 = (3*(k*k)+9*k)+(2*(3*k)+11) by omega, concat]
  rw [show 2*k+3 = 1+2*k+2 by omega, strip_all, odd_bridge]
  rfl

theorem final_step (t : Nat) : state (step (prehalt t)) = Z := rfl


def H (v : Nat) : Nat := (3*v)/2

def x : Nat → Nat
  | 0 => 8
  | n+1 => H (x n)

def credit : Nat → Int
  | 0 => 0
  | n+1 => if x n % 2 = 0 then credit n + 2 else credit n - 1

def normal (n : Nat) : Cfg := P (credit n).toNat (x n - 4) 0

-- Clock values are used only up to and including the first failed test.
def cost (v a : Nat) : Nat :=
  let k := (v-6)/2
  if v % 2 = 0 then 3*(k*k)+18*k+2*a+26
  else if a = 0 then 3*(k*k)+15*k+12
  else 3*(k*k)+18*k+20

def clock : Nat → Nat
  | 0 => 11
  | n+1 => clock n + cost (x n) (credit n).toNat

theorem x_bound (n : Nat) : 8 ≤ x n := by
  induction n with
  | zero => exact Nat.le_refl 8
  | succ n ih => rw [x, H]; omega

theorem clock_bound (n : Nat) : n ≤ clock n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [clock]
    have pos : 0 < cost (x n) (credit n).toNat := by
      unfold cost
      dsimp
      split <;> first | omega | (split <;> omega)
    omega

def safe (n : Nat) : Prop := ∀ i, i ≤ n → 0 ≤ credit i

theorem reach (n : Nat) (h : safe n) : run (clock n) blank = normal n := by
  induction n with
  | zero => exact startup
  | succ n ih =>
    have hn : 0 ≤ credit n := h n (by omega)
    have hnext : 0 ≤ credit (n+1) := h (n+1) (Nat.le_refl _)
    have hx := x_bound n
    rw [clock, concat, ih (fun i hi => h i (by omega))]
    let k := (x n - 6)/2
    by_cases he : x n % 2 = 0
    · have h0 : x n - 4 = 2*k+2 := by dsimp [k]; omega
      have h1 : x (n+1) - 4 = 3*k+5 := by rw [x, H]; dsimp [k]; omega
      have h2 : (credit (n+1)).toNat = (credit n).toNat + 2 := by
        rw [credit, if_pos he]; omega
      have hc : cost (x n) (credit n).toNat =
          3*(k*k)+18*k+2*(credit n).toNat+26 := by simp [cost, he, k]
      unfold normal
      rw [h0, h1, h2, hc, even_round]
    · rw [credit, if_neg he] at hnext
      have h0 : x n - 4 = 2*k+3 := by dsimp [k]; omega
      have h1 : x (n+1) - 4 = 3*k+6 := by rw [x, H]; dsimp [k]; omega
      have h2 : (credit n).toNat = (credit (n+1)).toNat + 1 := by
        rw [credit, if_neg he]; omega
      have ha : (credit n).toNat ≠ 0 := by omega
      have hc : cost (x n) (credit n).toNat = 3*(k*k)+18*k+20 := by
        simp [cost, he, ha, k]
      unfold normal
      rw [h0, h1, hc, h2, odd_round]

theorem first_failure (n : Nat) (hs : safe n) (hf : credit (n+1) < 0) :
    state (run (clock (n+1)) blank) = Z ∧
    ∀ u, u < clock (n+1) → state (run u blank) ≠ Z := by
  have hn : 0 ≤ credit n := hs n (Nat.le_refl _)
  have hx := x_bound n
  rw [credit] at hf
  split at hf
  · omega
  next he =>
    have ha : (credit n).toNat = 0 := by omega
    let k := (x n - 6)/2
    let last := clock n + (3*(k*k)+15*k+11)
    have h0 : x n - 4 = 2*k+3 := by dsimp [k]; omega
    have hp : run last blank = prehalt (3*k) := by
      unfold last
      rw [concat, reach n hs]
      unfold normal
      rw [ha, h0, final_round]
    have ht : clock (n+1) = last+1 := by
      rw [clock, ha]
      simp only [cost, if_neg he, if_pos (rfl : (0 : Nat) = 0)]
      dsimp [last, k]
      omega
    rw [ht]
    constructor
    · rw [concat, hp]
      exact final_step _
    · intro u hu
      have hh : state (run last blank) ≠ Z := by rw [hp]; simp [prehalt, state]
      exact no_early hh u (by omega)

theorem find_failure (n : Nat) (hf : credit n < 0) :
    ∃ m, safe m ∧ credit (m+1) < 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [credit] at hf
    | succ m =>
      by_cases h : safe m
      · exact ⟨m, h, hf⟩
      unfold safe at h
      simp only [Classical.not_forall, Classical.not_imp, Int.not_le] at h
      obtain ⟨i, hi, hbad⟩ := h
      exact ih i (by omega) hbad

theorem nonhalt_iff :
    (∀ t, state (run t blank) ≠ Z) ↔ (∀ n, 0 ≤ credit n) := by
  constructor
  · intro alive n
    apply Int.not_lt.mp
    intro hf
    obtain ⟨m, hs, hbad⟩ := find_failure n hf
    exact alive _ (first_failure m hs hbad).1
  · intro h t
    have hh : state (run (clock t) blank) ≠ Z := by
      rw [reach t (fun i _ => h i)]
      simp [normal, P, state]
    exact no_early hh t (clock_bound t)

theorem halt_iff :
    (∃ t, state (run t blank) = Z) ↔ (∃ n, credit n < 0) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hp : ∀ n, 0 ≤ credit n := fun n => Int.not_lt.mp (fun f => hn ⟨n, f⟩)
    obtain ⟨t, ht⟩ := h
    exact nonhalt_iff.mpr hp t ht
  · rintro ⟨n, hf⟩
    obtain ⟨m, hs, hbad⟩ := find_failure n hf
    exact ⟨_, (first_failure m hs hbad).1⟩


theorem three_odd (i q : Nat) (hq : q % 2 = 1) : (3^i * q) % 2 = 1 := by
  induction i with
  | zero => simpa using hq
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm (3^i) 3 q]
    omega

theorem even_block (t r q : Nat) (hx : x t = 2^r * q) :
    ∀ i, i ≤ r →
      x (t+i) = 2^(r-i) * (3^i * q) ∧ credit (t+i) = credit t + 2*(i:Int) := by
  intro i hi
  induction i with
  | zero => simp [hx]
  | succ i ih =>
    obtain ⟨hv,hc⟩ := ih (by omega)
    rw [show r-i = r-(i+1)+1 by omega, Nat.pow_succ, Nat.mul_right_comm _ 2 _] at hv
    have h0 : x (t+i) % 2 = 0 := by omega
    rw [Nat.add_succ t i, x, H, credit, if_pos h0, Nat.pow_succ 3,
        Nat.mul_right_comm (3^i) 3 q, ← Nat.mul_assoc]
    omega

theorem odd_block (t s p : Nat) (hy : x t = 2^s * p + 1) :
    ∀ i, i ≤ s →
      x (t+i) = 2^(s-i) * (3^i * p) + 1 ∧ credit (t+i) = credit t - (i:Int) := by
  intro i hi
  induction i with
  | zero => simp [hy]
  | succ i ih =>
    obtain ⟨hv,hc⟩ := ih (by omega)
    rw [show s-i = s-(i+1)+1 by omega, Nat.pow_succ, Nat.mul_right_comm _ 2 _] at hv
    have h1 : x (t+i) % 2 ≠ 0 := by omega
    rw [Nat.add_succ t i, x, H, credit, if_neg h1, Nat.pow_succ 3,
        Nat.mul_right_comm (3^i) 3 p, ← Nat.mul_assoc]
    constructor
    · have haux (k v : Nat) (he : k = v*2+1) : 3*k/2 = v*3+1 := by omega
      exact haux _ _ hv
    · rw [hc]; omega

theorem paired_runs (t r q s p : Nat) (hx : x t = 2^r * q) (hq : q % 2 = 1)
    (hy : 3^r * q = 2^s * p + 1) (hp : p % 2 = 1) :
    (∀ i, i < r → x (t+i) % 2 = 0) ∧
    x (t+r) = 3^r * q ∧ x (t+r) % 2 = 1 ∧
    (∀ i, i < s → x (t+r+i) % 2 = 1) ∧
    x (t+r+s) = 3^s * p + 1 ∧ x (t+r+s) % 2 = 0 ∧
    credit (t+r+s) = credit t + 2*(r:Int) - (s:Int) ∧
    ((∀ i, i ≤ r+s → 0 ≤ credit (t+i)) ↔
       (0 ≤ credit t ∧ 0 ≤ credit t + 2*(r:Int) - (s:Int))) := by
  have he := even_block t r q hx
  obtain ⟨hxr,hcr⟩ := he r (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hxr
  have ho := odd_block (t+r) s p (by rw [hxr, hy])
  obtain ⟨hxs,hcs⟩ := ho s (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hxs
  have hr := three_odd r q hq
  have hs := three_odd s p hp
  refine ⟨?_, hxr, by omega, ?_, hxs, by omega, by omega, ?_⟩
  · intro i hi
    have hv := (he i (by omega)).1
    rw [show r-i = r-(i+1)+1 by omega, Nat.pow_succ, Nat.mul_right_comm _ 2 _] at hv
    omega
  · intro i hi
    have hv := (ho i (by omega)).1
    rw [show s-i = s-(i+1)+1 by omega, Nat.pow_succ, Nat.mul_right_comm _ 2 _] at hv
    omega
  · constructor
    · intro h
      have h0 := h 0 (by omega)
      have hf := h (r+s) (by omega)
      rw [Nat.add_zero] at h0
      rw [← Nat.add_assoc] at hf
      omega
    · rintro ⟨h0, hf⟩ i hi
      by_cases hle : i ≤ r
      · have hci := (he i hle).2
        omega
      · have hci := (ho (i-r) (by omega)).2
        rw [show t+r+(i-r) = t+i by omega] at hci
        omega

-- The proposed plus-inside, minus-outside formula is false already at the first run.
theorem sign_counterexample :
    x 3 = 27 ∧ x 4 = 40 ∧ x 5 = 60 ∧ (27+1) = 2^2*7 ∧
    3^2*((27+1)/2^2)-1 = (62 : Nat) ∧ x 5 ≠ 62 ∧ x 4 % 2 = 0 := by decide

#print axioms sign_counterexample
#print axioms first_failure
#print axioms nonhalt_iff
#print axioms halt_iff
#print axioms paired_runs
end Antihydra
