import HydraWalk

/- Independent integer formulas for the literal machine, including the
   prehalt location and final population for every completion of F0. -/
namespace Audit.H
set_option autoImplicit false
open Q Move
variable (w : Bool) (d : Move)
local notation "M" => hydra w d

def x : Nat → Nat
  | 0 => 8
  | n+1 => x n + x n / 2

def evens : Nat → Nat
  | 0 => 0
  | n+1 => evens n + if x n % 2 = 0 then 1 else 0

def balance (n : Nat) : Int := 3*(evens n : Int) - n
def Safe (n : Nat) := ∀ j, j ≤ n → 0 ≤ balance j
def cost (v a : Nat) : Nat :=
  let u := v/2
  if v%2 = 0 then 3*(u*u)+2*a-1
  else if a = 0 then 3*(u*u)-3*u-6 else 3*(u*u)-7

def time : Nat → Nat
  | 0 => 11
  | n+1 => time n + cost (x n) (balance n).toNat

theorem lower (n : Nat) : 8 ≤ x n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [x]; omega

theorem next (n : Nat) :
    balance (n+1) = if x n % 2 = 0 then balance n + 2 else balance n - 1 := by
  unfold balance
  rw [evens]
  split <;> omega

theorem costs (k a : Nat) :
    cost (2*k+6) a = 3*(k*k)+18*k+2*a+26 ∧
    cost (2*k+7) (a+1) = 3*(k*k)+18*k+20 ∧
    cost (2*k+7) 0 = 3*(k*k)+15*k+12 := by
  simp only [cost, show (2*k+6)/2=k+3 by omega, show (2*k+7)/2=k+3 by omega,
    if_pos (show (2*k+6)%2=0 by omega), if_neg (show (2*k+7)%2≠0 by omega),
    Nat.add_mul,Nat.mul_add,if_neg (show a+1 ≠ 0 by omega),if_true]
  omega

theorem rise (n : Nat) : n ≤ time n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := lower n
    let k := x n / 2 - 3
    have p : x n = 2*k+6 ∨ x n = 2*k+7 := by unfold k; omega
    rw [time]
    rcases p with p|p
    · rw [p, (costs _ _).1]; omega
    · rw [p]
      cases (balance n).toNat with
      | zero => rw [(costs _ 0).2.2]; omega
      | succ a => rw [(costs _ a).2.1]; omega

def place (n : Nat) := (x n : Int)-7-n

theorem arrive (n : Nat) (h : Safe n) :
    Walk M (view blank) (time n) (place n)
      (gate (balance n).toNat (x n-4)) := by
  induction n with
  | zero => exact startup w d
  | succ n ih =>
    have a := h n (by omega)
    have b := h (n+1) (by omega)
    have lo := lower n
    have s := ih (fun j hj => h j (by omega))
    have y : x (n+1) = x n + x n / 2 := rfl
    let k := x n / 2 - 3
    by_cases he : x n % 2 = 0
    · have p : x n = 2*k+6 := by unfold k; omega
      have z : (balance (n+1)).toNat = (balance n).toNat + 2 := by
        rw [next, if_pos he]; omega
      rw [show x n-4=2*k+2 by omega] at s
      rw [z, show x (n+1)-4=3*k+5 by omega]
      exact (s.join (even w d (balance n).toNat k)).as
        (by rw [time, p, (costs _ _).1]) (by unfold place; omega)
    · have p : x n = 2*k+7 := by unfold k; omega
      have z : (balance n).toNat = (balance (n+1)).toNat + 1 := by
        rw [next, if_neg he] at b ⊢; omega
      rw [z, show x n-4=2*k+3 by omega] at s
      rw [show x (n+1)-4=3*k+6 by omega]
      exact (s.join (odd w d (balance (n+1)).toNat k)).as
        (by rw [time, z, p, (costs _ _).2.1]) (by unfold place; omega)

theorem checkpoint (n : Nat) (h : Safe n) :
    view (run M (time n) blank) = gate (balance n).toNat (x n-4) ∧
    (run M (time n) blank).p = (x n : Int)-7-n := by
  obtain ⟨v,y⟩ := (arrive w d n h).apply (s := blank) rfl
  exact ⟨v, by simpa [blank, place] using y⟩

def after (t : Nat) := fire (last t) (w,d,Z)

theorem last_count (t : Nat) {c : Raw} (v : view c = after w d t) :
    Score c (t+2+w.toNat) := by
  refine ⟨t+4, ?_⟩
  intro r hr
  rw [v]
  obtain ⟨u, h⟩ : ∃ u, r=u+4 := ⟨r-4, by omega⟩
  subst r
  cases d
  · change count nil (u+4) + 0 + (w.toNat + (1 + (1 + (0 + count (ones t nil) u)))) = _
    rw [count_nil, count_ones _ _ (by omega)]
    omega
  · change w.toNat + count nil (u+3) + 1 + (1 + (0 + count (ones t nil) (u+2))) = _
    rw [count_nil, count_ones _ _ (by omega)]
    omega

theorem first (n : Nat) (h : Safe n) (f : balance (n+1) < 0) :
    let t := time (n+1)
    let k := x n / 2 - 3
    let s := run M t blank
    First M t ∧
    view (run M (t-1) blank) = last (3*k+3) ∧
    (run M (t-1) blank).p = -(n:Int)-5 ∧
    s.p = -(n:Int)-5 + delta d ∧ view s = after w d (3*k+3) ∧
    Score s (x (n+1)-5+w.toNat) := by
  dsimp only
  have hn := h n (by omega)
  rw [next] at f
  split at f
  · omega
  next odd =>
    have z : (balance n).toNat = 0 := by omega
    let k := x n / 2 - 3
    have lo := lower n
    have p : x n = 2*k+7 := by unfold k; omega
    have eq : x (n+1) = 3*k+10 := by rw [x]; omega
    have pre := arrive w d n h
    rw [z,show x n-4 = 2*k+3 by omega] at pre
    have e := pre.join (fail w d k)
    let u := time n + (3*(k*k)+15*k+11)
    have ht : time (n+1) = u+1 := by
      rw [time, z, p, (costs k 0).2.2]; unfold u; omega
    have lastAt : Walk M (view blank) u (-(n:Int)-5) (last (3*k+3)) :=
      e.as rfl (by unfold place; omega)
    obtain ⟨v,y⟩ := lastAt.apply (s := blank) rfl
    have live : (run M u blank).q ≠ Z := by
      change (view (run M u blank)).q ≠ Z
      rw [v]; exact (by decide : F ≠ Z)
    have act : Walk M (last (3*k+3)) 1 (delta d) (after w d (3*k+3)) := by
      cases d <;> rfl
    obtain ⟨v',y'⟩ := (lastAt.join act).apply (s := blank) rfl
    have endq : (run M (u+1) blank).q = Z := by
      change (view (run M (u+1) blank)).q = Z
      rw [v']; cases d <;> rfl
    rw [ht, Nat.add_sub_cancel]
    refine ⟨⟨endq,fun j hj => noEarly live j (by omega)⟩, v, ?_, ?_, v', ?_⟩
    · simpa [blank] using y
    · simpa [blank] using y'
    · rw [show x (n+1)-5 = 3*k+3+2 by omega]
      exact last_count w d _ v'

theorem criterion :
    (∀ t, (run M t blank).q ≠ Z) ↔ (∀ n : Nat, (n:Int) ≤ 3*(evens n : Int)) := by
  constructor
  · intro alive n
    have h : ∀ j, Safe j := by
      intro j
      induction j with
      | zero =>
        intro i hi
        have e : i = 0 := by omega
        subst i; decide
      | succ j ih =>
        intro i hi
        by_cases small : i ≤ j
        · exact ih i small
        · have e : i = j+1 := by omega
          subst i
          by_cases f : balance (j+1) < 0
          · exact False.elim (alive _ (first w d j ih f).1.1)
          · omega
    have k := h n n (by omega)
    unfold balance at k
    omega
  · intro good t
    have h : Safe t := by
      intro j _
      have z := good j
      unfold balance
      omega
    have a := (checkpoint w d t h).1
    have live : (run M (time t) blank).q ≠ Z := by
      change (view (run M (time t) blank)).q ≠ Z
      rw [a]; exact (by decide : E ≠ Z)
    exact noEarly live t (rise t)

#print axioms checkpoint
#print axioms first
#print axioms criterion
end Audit.H
