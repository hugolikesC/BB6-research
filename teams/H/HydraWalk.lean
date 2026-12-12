import Walk

/- Independent cut points. Consume the long block two cells at a time at B,
   charging every move signed distance, including the eventual F0. -/
namespace Audit.H
set_option autoImplicit false
open Q Move
variable (w : Bool) (d : Move)
local notation "M" => hydra w d

def wall (a : Nat) : Side := push false (ones a nil)
def gate (a b : Nat) := right E (ones b (wall a)) nil
def fork (l : Side) (t : Nat) := left B l (wall t)
def last (t : Nat) := left F nil (ones 2 (wall t))

theorem scan (q : Q) (hq : q = A ∨ q = E) (l r : Side) (t : Nat) :
    Walk M (right q l (ones t r)) t t (right q (ones t l) r) := by
  induction t generalizing l with
  | zero => rfl
  | succ t ih =>
    have one : Walk M (right q l (ones (t+1) r)) 1 1 (right q (push true l) (ones t r)) := by
      rcases hq with rfl | rfl <;> rfl
    have seg := one.join (ih (push true l))
    rw [ones_tail] at seg
    exact seg.as (by omega) (by omega)

theorem startup : Walk M (view blank) 11 1 (gate 0 4) := by
  have p : Walk M (view blank) 2 0 (left C (push true nil) (push false nil)) := rfl
  rw [push_zero] at p
  have q : Walk M (left C (push true nil) nil) 3 (-3) (right A nil (wall 3)) := rfl
  have r : Walk M (right A nil (wall 3)) 2 0 (right E nil (ones 4 nil)) := rfl
  have h : wall 0 = nil := push_zero
  unfold gate
  rw [h]
  exact (((p.join q).join r).join (scan w d E (.inr rfl) nil nil 4)).as rfl rfl

theorem sweep (l r : Side) (t : Nat) :
    Walk M (left C (ones t l) r) t (-(t:Int)) (left C l (ones t r)) := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    have one : Walk M (left C (ones (t+1) l) r) 1 (-1)
        (left C (ones t l) (push true r)) := rfl
    have seg := one.join (ih (push true r))
    rw [ones_tail] at seg
    exact seg.as (by omega) (by omega)

theorem enter (l : Side) (t : Nat) :
    Walk M (right E (ones 2 l) (wall t)) (2*t+9) (-3) (fork l (t+3)) := by
  let a := push false (push true l)
  have p : Walk M (right E (ones 2 l) (wall t)) 2 0 (right A a (ones (t+1) nil)) := rfl
  have q : Walk M (right A (ones (t+1) a) nil) 2 0
      (left C (ones (t+2) a) (push false nil)) := rfl
  rw [push_zero] at q
  have r : Walk M (left C a (ones (t+2) nil)) 2 (-2) (fork l (t+3)) := rfl
  have s := (((p.join (scan w d A (.inl rfl) a nil (t+1))).join q).join
    (sweep w d a nil (t+2))).join r
  exact s.as (by omega) (by omega)

theorem eat (l : Side) (t : Nat) :
    Walk M (fork (ones 2 l) t) (2*t+12) (-2) (fork l (t+3)) := by
  have p : Walk M (fork (ones 2 l) t) 3 1 (right E (ones 2 l) (wall t)) := rfl
  exact (p.join (enter w d l t)).as (by omega) rfl

theorem pairs (l : Side) (k : Nat) :
    Walk M (fork (ones (2*k) l) 3) (3*(k*k)+15*k) (-2*(k:Int)) (fork l (3*k+3)) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have s := (ih (ones 2 l)).join (eat w d l (3*k+3))
    rw [← ones_add, show 2*k+2=2*(k+1) by omega, show 3*k+3+3=3*(k+1)+3 by omega] at s
    exact s.as (by simp only [Nat.succ_mul,Nat.mul_succ]; omega) (by omega)

theorem reduce (a r k : Nat) :
    Walk M (gate a (2*k+2+r)) (3*(k*k)+15*k+9) (-2*(k:Int)-3)
      (fork (ones r (wall a)) (3*k+3)) := by
  have p := enter w d (ones (2*k) (ones r (wall a))) 0
  have h : wall 0 = nil := push_zero
  rw [h] at p
  have s := p.join (pairs w d (ones r (wall a)) k)
  rw [←ones_add, ←ones_add, show 2+2*k+r=2*k+2+r by omega] at s
  exact s.as (by omega) (by omega)

theorem even_exit (a t : Nat) :
    Walk M (fork (wall a) (t+1)) (2*a+t+15) ((t:Int)+3) (gate (a+2) (t+3)) := by
  let z := push false (wall (t+1))
  have p : Walk M (fork (wall a) (t+1)) 1 (-1) (left C (ones a nil) z) := rfl
  have q : Walk M (left C nil (ones a z)) 5 (-1)
      (right E (push true nil) (ones (a+2) z)) := rfl
  have r : Walk M (right E (ones (a+3) nil) z) 6 2
      (right E (ones 2 (wall (a+2))) (ones (t+1) nil)) := rfl
  have s := (((p.join (sweep w d nil z a)).join q).join
     (scan w d E (.inr rfl) (push true nil) z (a+2)))
  rw [ones_tail] at s
  have u := (s.join r).join (scan w d E (.inr rfl) (ones 2 (wall (a+2))) nil (t+1))
  rw [←ones_add] at u
  exact u.as (by omega) (by omega)

theorem odd_exit (a t : Nat) :
    Walk M (fork (ones 1 (wall (a+1))) (t+1)) (9+t) ((t:Int)+3) (gate a (t+4)) := by
  have p : Walk M (fork (ones 1 (wall (a+1))) (t+1)) 3 (-1)
      (right A (wall a) (ones 2 (wall (t+1)))) := rfl
  have q : Walk M (right A (ones 2 (wall a)) (wall (t+1))) 3 1
      (right E (ones 3 (wall a)) (ones (t+1) nil)) := rfl
  have s := ((p.join (scan w d A (.inl rfl) (wall a) (wall (t+1)) 2)).join q).join
    (scan w d E (.inr rfl) (ones 3 (wall a)) nil (t+1))
  rw [←ones_add] at s
  exact s.as (by omega) (by omega)

theorem even (a k : Nat) :
    Walk M (gate a (2*k+2)) (3*(k*k)+18*k+2*a+26) ((k:Int)+2) (gate (a+2) (3*k+5)) :=
  ((reduce w d a 0 k).join (even_exit w d a (3*k+2))).as (by omega) (by omega)

theorem odd (a k : Nat) :
    Walk M (gate (a+1) (2*k+3)) (3*(k*k)+18*k+20) ((k:Int)+2) (gate a (3*k+6)) :=
  ((reduce w d (a+1) 1 k).join (odd_exit w d a (3*k+2))).as (by omega) (by omega)

theorem fail (k : Nat) :
    Walk M (gate 0 (2*k+3)) (3*(k*k)+15*k+11) (-2*(k:Int)-5) (last (3*k+3)) := by
  have p : Walk M (fork (ones 1 (wall 0)) (3*k+3)) 2 (-2) (last (3*k+3)) := rfl
  exact ((reduce w d 0 1 k).join p).as (by omega) (by omega)

end Audit.H
