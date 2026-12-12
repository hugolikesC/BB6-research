import Panel

/- The remaining two cells of padding are spent on the final exit.
   The length of the left stack at the end determines the exact coordinate. -/
namespace Audit.Window
set_option autoImplicit false
local notation "y" => true
local notation "o" => false

def fresh (L a : Nat) : Bits := fill a ++ o :: fill (L+1)
def region (k L a : Nat) := encode (fresh L a) (hdr k)
def terminal (L a b : Nat) : Frame :=
  ⟨.Z,[y,y,y,o,y,o,o,y] ++ region 0 L a, fill (3*b+2)⟩

theorem hdr_pair (k : Nat) :
    hdr (k+1) = headBlock ++ o :: o :: List.replicate (2*k) false := by
  unfold hdr
  rw [show 2*(k+1)=2*k+2 by omega,List.replicate_succ,List.replicate_succ]

theorem use_pair (k : Nat) (r : Bits) :
    Path (edge (hdr (k+1)) r) 24 (carry (hdr k) (y::y::r)) := by
  rw [hdr_pair]
  rfl

theorem fresh_info (L a : Nat) :
    num (fresh L a) + 1 = 2^a * (2^(L+2)-1) ∧
    (fresh L a).length = L+a+2 ∧ pop (fresh L a) = L+a+1 := by
  unfold fresh
  constructor
  · rw [num_fill,num,fullval,g,Nat.pow_succ 2 (L+1)]
    have p : 0 < 2^(L+1) := Nat.pow_pos (by decide)
    congr 1
    simp; omega
  · rw [plus,pop,pop_fill,pop_fill]
    simp [fill]
    omega

theorem zero_path (k : Nat) (w : Bits) (a m b : Nat) (z : num w = 0) :
    Path (gate (k+1) w (3*a+m) b) (12*w.length+12*a+3*m+53)
      (carry (region k w.length a) (fill (m+4) ++ trail b)) := by
  have p := unwind (k+1) w (3*a+m) b
  rw [empty w _ z] at p
  have u := (p.join (west _ _ _ (hdr_nonempty _))).join (use_pair k _)
  let out := fill (3*a+m+3) ++ trail b
  have e : y :: y :: (fill (3*w.length) ++ middle (3*a+m) b) =
      fill (3*(w.length+2)) ++ (o::out) := by
    rw [show 3*(w.length+2)=2+(3*w.length+4) by omega,
        concat 2,concat (3*w.length) 4]
    rfl
  rw [e] at u
  have v := u.join (pack _ _ (w.length+2))
  let s := encode (fill (w.length+1)) (hdr k)
  have short : Path (carry (bit y ++ s) (o::out)) 6 (carry (bit o ++ s) (y::out)) := rfl
  rw [fill_next (w.length+1),encode] at v
  have q := v.join short
  have f : y::out = fill (3*a) ++ (fill (m+4) ++ trail b) := by
    rw [←concat,show 3*a+(m+4)=3*a+m+3+1 by omega,fill_next,List.cons_append]
  rw [f] at q
  unfold region fresh
  rw [encode_append]
  exact (q.join (pack _ _ a)).as (by omega)

def resetCost (L a b : Nat) := 12*(L+a)+3*b+97+burn b

theorem reset (k : Nat) (w : Bits) (a b : Nat) (z : num w = 0) :
    Path (gate (k+1) w (3*a+1) b) (resetCost w.length a b)
      (gate k (fresh w.length a) (3*b+2) (g b)) := by
  have turn : Path (carry (region k w.length a) (fill 5 ++ trail b)) 9
      (carry (fill 2 ++ marked (fresh w.length a) k) (fill (3*(b+1)))) := rfl
  have q := ((zero_path k w a 1 b z).join turn).join (tail b _ (by simp [fill]))
  unfold gate
  rw [concat (3*b) 2]
  exact q.as (by unfold resetCost; omega)

def endCost (L a : Nat) := 12*(L+a)+60

theorem halt (w : Bits) (a b : Nat) (z : num w = 0) :
    Path (gate 1 w (3*a) b) (endCost w.length a) (terminal w.length a b) := by
  have last : Path (carry (region 0 w.length a) (fill 4 ++ trail b)) 7
      (terminal w.length a b) := by
    unfold trail
    rw [show 3*(b+1)=3*b+2+1 by omega,fill_next]
    rfl
  exact ((zero_path 0 w a 0 b z).join last).as (by unfold endCost; omega)

theorem size (w l : Bits) :
    (encode w l).length = 3*w.length + l.length ∧
    pop (encode w l) + 2*pop w = 3*w.length + pop l := by
  induction w with
  | nil => simp [encode,pop]
  | cons b w ih =>
    cases b <;> simp [encode,bit,pop] <;> omega

theorem result (L a b : Nat) :
    (terminal L a b).l.length = 3*(L+a)+20 ∧
    pop (terminal L a b).l + pop (terminal L a b).r = L+a+3*b+16 := by
  obtain ⟨_,h,p⟩ := fresh_info L a
  obtain ⟨u,v⟩ := size (fresh L a) (hdr 0)
  rw [show (hdr 0).length=6 from rfl,h] at u
  rw [show pop (hdr 0)=5 from rfl,h,p] at v
  unfold terminal region
  simp only [List.length_append,List.length_cons,List.length_nil,plus,pop_fill,pop,
    Bool.toNat_true,Bool.toNat_false]
  omega
end Audit.Window
