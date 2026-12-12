import Borrow
namespace Audit.Window
set_option autoImplicit false
local notation "y" => true
local notation "o" => false

theorem encode_append (w x l : Bits) :
    encode (w++x) l = encode w (encode x l) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.cons_append, encode, ih, encode]

theorem pack (l r : Bits) (b : Nat) :
    Path (carry l (fill (3*b) ++ r)) (3*b) (carry (encode (fill b) l) r) := by
  induction b generalizing l with
  | zero => rfl
  | succ b ih =>
    have p := (convert l (fill (3*b) ++ r)).join (ih (bit y ++ l))
    have e : encode (fill b) (bit y ++ l) = encode (fill (b+1)) l := by
      rw [fill_add,encode_append]
      rfl
    rw [e] at p
    rw [show 3*b.succ=3+3*b by omega,concat]
    exact p

theorem pop_fill (b : Nat) : pop (fill b) = b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [fill_next,pop,ih]; simp [Nat.add_comm]

theorem num_fill (b : Nat) (l : Bits) :
    num (fill b ++ l) + 1 = 2^b * (num l + 1) := by
  induction b with
  | zero => simp [fill]
  | succ b ih =>
    rw [fill_next,List.cons_append,num,Nat.pow_succ,Nat.mul_comm (2^b),
        Nat.mul_assoc, ←ih]
    simp; omega

def g (b : Nat) := 2^b-1
def burn (b : Nat) := bill (g b) 0 b

theorem fullval (b : Nat) : num (fill b) = g b := by
  have h := num_fill b []
  simp [num] at h
  unfold g
  omega

theorem clear (b : Nat) (l : Bits) (h : l ≠ []) :
    Path (edge (encode (fill b) l) (tailBlock 0)) (burn b)
      (edge (fill (3*b) ++ l) (tailBlock (g b))) := by
  have p := drain _ (fill b) l 0 (fullval b) h
  rw [pop_fill, show (fill b).length=b by simp [fill],Nat.zero_add] at p
  exact p

theorem start : Path blankF 27965 (gate 3 (fill 3) 20 63) := by
  have p := prefix821.join (clear 6 (fill 2 ++ marked (fill 3) 3) (by simp [fill]))
  exact p

theorem tail (b : Nat) (l : Bits) (h : l ≠ []) :
    Path (carry l (fill (3*(b+1)))) (3*b+32+burn b)
      (edge (fill (3*b) ++ l) (tailBlock (g b))) := by
  have tiny (q : Bits) (hq : q ≠ []) :
      Path (carry q (fill 3)) 32 (edge q (tailBlock 0)) := by
    cases q with
    | nil => contradiction
    | cons => rfl
  rw [show 3*(b+1)=3*b+3 by omega,fill_add]
  exact ((pack l (fill 3) b).join (tiny _ (encoded (fill b) h))).join (clear b l h)

def trail (b : Nat) := o::o::fill (3*(b+1))
def middle (h b : Nat) := y::y::y::y::o::(fill (h+3) ++ trail b)

theorem cut (l r : Bits) (h : l ≠ []) :
    Path (edge (mark++l) r) 17 (edge l (y::y::y::y::o::r)) := by
  cases l with
  | nil => contradiction
  | cons => rfl

theorem hdr_nonempty (k : Nat) : hdr k ≠ [] := by simp [hdr,headBlock]

theorem unwind (k : Nat) (w : Bits) (h b : Nat) :
    Path (gate k w h b) (3*h+17) (edge (encode w (hdr k)) (middle h b)) := by
  have a := west h (marked w k) (tailBlock b) (by simp [marked,mark])
  have p := a.join (cut _ _ (encoded w (hdr_nonempty k)))
  unfold middle
  rw [concat]
  exact p

theorem build (k : Nat) (w : Bits) (h b : Nat) :
    Path (carry (encode w (hdr k)) (middle h b)) (42+h+3*b+burn b)
      (gate k w (h+3*b+5) (g b)) := by
  let l := marked w k
  have a : Path (carry (encode w (hdr k)) (middle h b)) 5
      (readA (y::l) (fill (h+3) ++ trail b)) := rfl
  have c (z : Bits) : Path (readA z (trail b)) 2 (carry (y::z) (fill (3*(b+1)))) := rfl
  have r := (a.join (east _ _ _)).join (c _)
  have u := r.join (tail b _ (by simp))
  rw [fill_end (h+3) l] at u
  unfold gate
  rw [show h+3*b+5=3*b+(h+3+2) by omega,concat,fill_next,fill_next]
  exact u.as (by omega)

theorem inc (k : Nat) (w : Bits) (h b : Nat) (pos : num w > 0) :
    Path (gate k w h b) (63+4*h+3*b+burn b+12*borrow w)
      (gate k (dec w) (h+3*b+5) (g b)) := by
  have p := (unwind k w h b).join (subtract1 w _ _ pos (hdr_nonempty k))
  exact (p.join (build k (dec w) h b)).as (by omega)

end Audit.Window
