import Samples
import Gaps

/- No safe semilinear sections at all reached checkpoints of the two raw
   machines, even when the two flags use different predicates. -/
namespace GapReview
open Ternary

def point (p : Pair) (i : Nat) : Pair := (arRun i (some p)).getD (0,0)

theorem present {p : Pair} (h : ¬Hit p) (i : Nat) :
    arRun i (some p) = some (point p i) := by
  unfold point
  cases k : arRun i (some p) with
  | none => exact False.elim (h ⟨i,k⟩)
  | some z => rfl

theorem point_good {p : Pair} (h : ¬Hit p) (i : Nat) :
    Safe (point p i).1 (point p i).2 ∧ 2 ≤ (point p i).2 := by
  apply RawReview.good
  rintro ⟨t,bad⟩
  exact h ⟨i+t,by rw [ar_add,present h]; exact bad⟩

theorem track {p : Pair} (h : ¬Hit p) :
    Track (fun i => (point p i).1) (fun i => (point p i).2) := by
  constructor
  · intro i
    have s := (point_good h i).1
    exact ⟨s.1,s.2.1⟩
  · intro i
    have next := present h (i+1)
    rw [ar_add,present h i,arRun,arRun] at next
    have g := point_good h i
    unfold AStep BStep
    dsimp only
    cases k : point p i with
    | mk x y =>
      rw [k] at g next
      have ⟨s,b⟩ : Safe x y ∧ 2 ≤ y := g
      have a := s.1
      rw [arStep, if_neg (by omega : ¬(x = 0 ∨ y ≤ 1))] at next
      rcases s.guard with gt|gt
      · rw [if_pos (by omega : y ≤ x)] at next
        rw [← Option.some.inj next]
        exact .inl ⟨gt,rfl,rfl⟩
      · rw [if_neg (by omega : ¬y ≤ x)] at next
        rw [← Option.some.inj next]
        exact .inr ⟨gt,rfl,rfl⟩

theorem omitted {p : Pair} (h : ¬Hit p) {S : Region} (sm : Semi S) (sa : AllSafe S) :
    ∃ n, ∀ k q, n ≤ k → k ≤ n+1 → arRun k (some p) = some q → ¬ S q.1 q.2 := by
  obtain ⟨n,_,w⟩ := gaps (track h) sm sa 0 1
  refine ⟨n,?_⟩
  intro k q lo hi hk
  have t := w (k-n) (by omega)
  rw [show n+(k-n) = k by omega] at t
  rw [present h k] at hk
  rwa [← Option.some.inj hk]

def shift (S : Region) (r s : Nat) : Region :=
  fun x y => ∃ a b, S a b ∧ x = a+r ∧ y = b+s
def flip (S : Region) : Region := fun x y => S y x

theorem shifted {S : Region} (h : Semi S) (r s : Nat) : Semi (shift S r s) := by
  induction h with
  | empty =>
    have e : shift (fun _ _ => False) r s = fun _ _ => False := by
      funext x y
      simp [shift]
    rw [e]
    exact .empty
  | @piece S p =>
    obtain ⟨a,b,f,w⟩ := p
    refine .piece ⟨a+r,b+s,⟨a,b,f,rfl,rfl⟩,?_⟩
    rintro _ _ ⟨x,y,e,rfl,rfl⟩
    obtain ⟨u,v,m,n,p⟩ := w x y e
    refine ⟨u,v,by omega,by omega,?_⟩
    rintro _ _ ⟨c,d,k,rfl,rfl⟩
    exact ⟨c+u,d+v,p c d k,by omega,by omega⟩
  | @union S T _ _ l k =>
    have e : shift (fun x y => S x y ∨ T x y) r s =
        fun x y => shift S r s x y ∨ shift T r s x y := by
      funext x y
      apply propext
      constructor
      · rintro ⟨a,b,p|p,g,j⟩
        · exact .inl ⟨a,b,p,g,j⟩
        · exact .inr ⟨a,b,p,g,j⟩
      · rintro (⟨a,b,p,g,j⟩|⟨a,b,p,g,j⟩)
        · exact ⟨a,b,.inl p,g,j⟩
        · exact ⟨a,b,.inr p,g,j⟩
    rw [e]
    exact .union l k

theorem flipped {S : Region} (h : Semi S) : Semi (flip S) := by
  induction h with
  | empty => exact .empty
  | @piece S p =>
    obtain ⟨a,b,f,w⟩ := p
    refine .piece ⟨b,a,f,?_⟩
    intro x y e
    obtain ⟨u,v,m,n,p⟩ := w y x e
    exact ⟨v,u,n,m,fun c d k => p d c k⟩
  | union _ _ l k => exact .union l k

abbrev Sections := Bool → Region
def image446 (U : Sections) : Region :=
  fun m n => shift (flip (U false)) 0 5 m n ∨ shift (U true) 5 1 m n
def image468 (U : Sections) : Region :=
  fun m n => shift (U false) 2 2 m n ∨ shift (flip (U true)) 2 3 m n

def Included (U : Sections) (z : Label) := U z.1 z.2.1 z.2.2
def Sound (U : Sections) (M : Machine) (cfg : Label → Cfg) :=
  ∀ z, Included U z → ¬Halts M (cfg z)
def Seen (M : RawReview.Table) (cfg : Label → Cfg) (t : Nat) (z : Label) :=
  RawReview.encodeT (RawReview.run M t RawReview.blank) = cfg z

theorem sound446 {U : Sections} (h : Sound U m446 Line446.cfg) :
    AllSafe (image446 U) := by
  rintro x y (⟨a,b,k,hx,hy⟩|⟨a,b,k,hx,hy⟩) <;> rw [hx,hy]
  · exact (RawReview.good (x:=a) (y:=b+5) fun u =>
      h (false,b,a) k ((Line446.equivalent _).mpr u)).1
  · exact (RawReview.good (x:=a+5) (y:=b+1) fun u =>
      h (true,a,b) k ((Line446.equivalent _).mpr u)).1

theorem sound468 {U : Sections} (h : Sound U m468 Line468.cfg) :
    AllSafe (image468 U) := by
  rintro x y (⟨a,b,k,hx,hy⟩|⟨a,b,k,hx,hy⟩) <;> rw [hx,hy]
  · exact (RawReview.good (x:=a+2) (y:=b+2) fun u =>
      h (false,a,b) k ((Line468.equivalent _).mpr u)).1
  · exact (RawReview.good (x:=a+2) (y:=b+3) fun u =>
      h (true,b,a) k ((Line468.equivalent _).mpr u)).1

theorem mem446 {U : Sections} (z : Label) (hz : Included U z) :
    image446 U (Line446.xy z).1 (Line446.xy z).2 := by
  rcases z with ⟨p,a,c⟩
  cases p
  · exact .inl ⟨c,a,hz,rfl,rfl⟩
  · exact .inr ⟨a,c,hz,rfl,rfl⟩

theorem mem468 {U : Sections} (z : Label) (hz : Included U z) :
    image468 U (Line468.xy z).1 (Line468.xy z).2 := by
  rcases z with ⟨p,a,b⟩
  cases p
  · exact .inl ⟨a,b,hz,rfl,rfl⟩
  · exact .inr ⟨b,a,hz,rfl,rfl⟩
open RawReview (code446 code468)

set_option maxRecDepth 4000 in
theorem miss446 (U : Sections) (sem : ∀ p, Semi (U p)) (safe : Sound U m446 Line446.cfg) :
    ∃ t z, Seen code446 Line446.cfg t z ∧ ¬Included U z := by
  have initial : Seen code446 Line446.cfg 127 (false,4,1) := by
    unfold Seen
    rw [RawReview.runT _ _ RawReview.step446,RawReview.blankT]
    exact entry446
  by_cases f : Included U (false,4,1)
  · have h : ¬Hit (1,9) := fun k =>
      safe _ f ((Line446.equivalent _).mpr k)
    have sm : Semi (image446 U) :=
      .union (shifted (flipped (sem false)) 0 5) (shifted (sem true) 5 1)
    obtain ⟨n,w⟩ := omitted h sm (sound446 safe)
    have alive : ¬RawReview.halted code446 := fun k =>
      h ((hit_iff_diagonal 1 9 (by omega) (by omega)).mpr (RawReview.start446.mp k))
    obtain ⟨z,t,k,r,a,l,u,_⟩ := RawReview.sampled446 alive n
    exact ⟨127+t,z,r,fun b => w k _ l u a (mem446 z b)⟩
  · exact ⟨127,_,initial,f⟩

set_option maxRecDepth 4000 in
theorem miss468 (U : Sections) (sem : ∀ p, Semi (U p)) (safe : Sound U m468 Line468.cfg) :
    ∃ t z, Seen code468 Line468.cfg t z ∧ ¬Included U z := by
  have initial : Seen code468 Line468.cfg 76 (false,2,0) := by
    unfold Seen
    rw [RawReview.runT _ _ RawReview.step468,RawReview.blankT]
    exact entry468
  by_cases f : Included U (false,2,0)
  · have h : ¬Hit (4,2) := fun k =>
      safe _ f ((Line468.equivalent _).mpr k)
    have sm : Semi (image468 U) :=
      .union (shifted (sem false) 2 2) (shifted (flipped (sem true)) 2 3)
    obtain ⟨n,w⟩ := omitted h sm (sound468 safe)
    have alive : ¬RawReview.halted code468 := fun k =>
      h ((hit_iff_diagonal 4 2 (by omega) (by omega)).mpr (RawReview.start468.mp k))
    obtain ⟨z,t,k,r,a,l,u,_⟩ := RawReview.sampled468 alive n
    exact ⟨76+t,z,r,fun b => w k _ l u a (mem468 z b)⟩
  · exact ⟨76,_,initial,f⟩

#print axioms miss446
#print axioms miss468
end GapReview
