import Start

/- One decrement and the return from the far right. The hypothesis l ≠ []
   is essential at any endpoint where E scans the last cell of l. -/
namespace Audit.Window
set_option autoImplicit false
local notation "y" => true
local notation "o" => false

theorem fill_add (i j : Nat) : fill (i+j) = fill i ++ fill j := by
  unfold fill
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem fill_next (i : Nat) : fill (i+1) = y :: fill i := List.replicate_succ

theorem concat (i j : Nat) (l : Bits) :
    fill (i+j) ++ l = fill i ++ (fill j ++ l) := by rw [fill_add,List.append_assoc]

theorem fill_end (i : Nat) (l : Bits) :
    fill i ++ (y::l) = y :: (fill i ++ l) := by
  have h := concat i 1 l
  rw [fill_next,List.cons_append] at h
  exact h.symm

theorem full {l : Bits} (u : Bits) (h : l ≠ []) : u ++ l ≠ [] := by simp [h]

theorem encoded {l : Bits} (w : Bits) (h : l ≠ []) : encode w l ≠ [] := by
  cases w with
  | nil => exact h
  | cons v w => cases v <;> simp [encode,bit]

theorem west1 (l r : Bits) (h : l ≠ []) :
    Path (edge (y::l) r) 3 (edge l (y::r)) := by
  cases l with
  | nil => contradiction
  | cons => rfl

theorem west (n : Nat) (l r : Bits) (h : l ≠ []) :
    Path (edge (fill n ++ l) r) (3*n) (edge l (fill n ++ r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have p := (west1 _ r (full (fill n) h)).join (ih (y::r))
    rw [fill_end] at p
    rw [fill_next,List.cons_append,List.cons_append]
    exact p.as (by omega)

theorem east (n : Nat) (l r : Bits) :
    Path (readA l (fill n ++ r)) n (readA (fill n ++ l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have p : Path (readA l (y::(fill n ++ r))) 1 (readA (y::l) (fill n ++ r)) := rfl
    have s := p.join (ih (y::l))
    rw [fill_end] at s
    rw [fill_next,List.cons_append,List.cons_append]
    exact s.as (by omega)

def num : Bits → Nat
  | [] => 0
  | v::w => 2*num w + v.toNat

def dec : Bits → Bits
  | [] => []
  | false::w => true::dec w
  | true::w => false::w

def borrow : Bits → Nat
  | false::w => borrow w + 1
  | _ => 0

theorem numeric (w : Bits) : pop w ≤ num w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons v w ih => rw [num,pop]; omega

theorem decrement (w : Bits) (h : 0 < num w) :
    num (dec w) + 1 = num w ∧ (dec w).length = w.length ∧
    pop (dec w) + 1 = pop w + borrow w := by
  induction w with
  | nil => contradiction
  | cons v w ih =>
    cases v
    · simp [num] at h
      obtain ⟨e,l,p⟩ := ih (by omega)
      simp [dec,num,pop,borrow]
      omega
    · simp [dec,num,pop,borrow,Nat.add_comm]

theorem convert (l r : Bits) :
    Path (carry l (bit o ++ r)) 3 (carry (bit y ++ l) r) := rfl

theorem subtract1 (w l r : Bits) (p : 0 < num w) (h : l ≠ []) :
    Path (edge (encode w l) r) (4 + 12*borrow w) (carry (encode (dec w) l) r) := by
  induction w generalizing r with
  | nil => contradiction
  | cons v w ih =>
    cases v
    · simp [num] at p
      have s := (west 3 (encode w l) r (encoded w h)).join (ih (bit o ++ r) (by omega))
      have u := s.join (convert (encode (dec w) l) r)
      exact u.as (by rw [borrow]; omega)
    · rfl

theorem empty (w l : Bits) (h : num w = 0) :
    encode w l = fill (3*w.length) ++ l := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    cases v
    · simp [num] at h
      rw [encode,ih (by omega),List.length_cons,
        show 3*(w.length+1)=3+3*w.length by omega,concat]
      rfl
    · simp [num] at h

theorem turn (l : Bits) : Path (readA l []) 4 (edge (y::l) [y]) := rfl

theorem endTurn (l r : Bits) (h : l ≠ []) :
    Path (edge (o::y::y::y::y::l) r) 11 (edge l (y::y::y::o::o::r)) := by
  cases l with
  | nil => contradiction
  | cons => rfl

theorem bounce (l : Bits) (j : Nat) (h : l ≠ []) :
    Path (carry l (y::y::y::o::o::fill (3*j))) (32+12*j) (edge l (tailBlock j)) := by
  let p := o::y::y::y::y::l
  have start : Path (carry l (y::y::y::o::o::fill (3*j))) 11
      (readA (y::p) (fill (3*j))) := rfl
  have rr := east (3*j) (y::p) []
  rw [List.append_nil] at rr
  have a := (start.join rr).join (turn _)
  rw [fill_end] at a
  have b := west (3*j+2) p [y] (by simp [p])
  have s := (a.join b).join (endTurn l _ h)
  have eq : fill (3*j+2) ++ [y] = fill (3*(j+1)) := by
    rw [show [y] = fill 1 from rfl, ←fill_add, show 3*j+2+1=3*(j+1) by omega]
  rw [eq] at s
  exact s.as (by omega)

def bill (n b p : Nat) := 6*n*(n+2*b+9)-12*p

theorem drain (n : Nat) (w l : Bits) (b : Nat) (v : num w = n) (h : l ≠ []) :
    Path (edge (encode w l) (tailBlock b)) (bill n b (pop w))
      (edge (fill (3*w.length) ++ l) (tailBlock (b+n))) := by
  induction n generalizing w b with
  | zero =>
    rw [empty w l v, show bill 0 b (pop w) = 0 by simp [bill]]
    rfl
  | succ n ih =>
    have pos : 0 < num w := by omega
    obtain ⟨e,len,p⟩ := decrement w pos
    have first := (subtract1 w l _ pos h).join
      (bounce (encode (dec w) l) (b+1) (encoded _ h))
    have s := first.join (ih (dec w) (b+1) (by omega))
    rw [len,show b+1+n=b+n.succ by omega] at s
    refine s.as ?_
    have u := numeric (dec w)
    unfold bill
    simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
end Audit.Window
