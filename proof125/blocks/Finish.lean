import blocks.Piece
import jumps.AllBands295
import writer.Certificate
import WithLift295

/-! The arithmetic join, independent of the choice of block lengths. -/
namespace Check295.Pieces
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 32768
set_option maxHeartbeats 1500000

def prefixEq : List Nat → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | x::a,y::b => (x == y) && prefixEq a b

theorem prefix_real {xs ys : List Nat} (p : prefixEq xs ys = true) :
    ∃ suffix, ys = xs ++ suffix := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,rfl⟩
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [prefixEq,Bool.and_eq_true,beq_iff_eq] at p
      obtain ⟨s,h⟩ := ih p.2
      exact ⟨s,by rw [List.cons_append,p.1,h]⟩

theorem representation {p : Point} {vs orig : List Nat}
    (init : p.s = ⟨18,6763,10944,8850,1,[]⟩)
    (hpref : prefixEq vs (6068 :: orig) = true)
    (old : ∃ tail, anchor.cfg.Q = 6068 :: (orig ++ tail)) :
    Represents baseSum 0 (fill p.s vs) anchor.cfg.Q := by
  obtain ⟨suffix,cut⟩ := prefix_real hpref
  obtain ⟨tail,all⟩ := old
  have complete : anchor.cfg.Q = vs ++ (suffix ++ tail) := by
    rw [← List.append_assoc,← cut]
    exact all
  obtain ⟨a,b,c,d,e,_⟩ := represents_anchor
  rw [init]
  exact ⟨a,b,c,d,e,suffix ++ tail,complete⟩

theorem finish {p z : Point} {old : List Nat}
    (init : p.s.n = 18 ∧ p.s.x = 8850 ∧ p.i = 0)
    (beginning : Represents baseSum 0 (fill p.s old) anchor.cfg.Q)
    (first : p.r = .more start) (last : z.r = .reached)
    (small : 48586+7*z.i+100 ≤ H)
    (path : Piece p z old) :
    ∃ t E, Writes seed125 E t ∧ ReadCert 4 1 ([4,12,26,49] ++ E) := by
  obtain ⟨b,f,c,h⟩ := path
  obtain ⟨k,prod⟩ := f.produces
  obtain ⟨vs,u,e,w,matchers⟩ := produce_sound beginning prod
  change Writes ⟨p.s.n,anchor.cfg.Q,p.s.x⟩ vs u at w
  rw [init.1,init.2.1] at w
  rw [first,last] at h
  rw [init.2.2,Nat.zero_add] at c
  have pass := Link.done (segment windows h)
  have read := lift_writer_entries matchers (length_of_count c small) pass
  refine ⟨u,warmOutputs ++ vs,concat setup.1 w,?_⟩
  rw [← List.append_assoc]
  exact warm_reader vs read

#print axioms finish
end Check295.Pieces
