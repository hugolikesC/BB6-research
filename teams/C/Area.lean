import Std
/- Determinant argument of ENTROPY.md. Work over integers, with 3 as
the only possible nontrivial denominator in an affine step. -/
namespace Late.Area

structure Point where
  s : Int
  y : Int

structure Rule where
  g : Int
  a : Int
  b : Int
  c : Int
  d : Int

def Maps (R : Rule) (p q : Point) : Prop :=
  q.s = p.s+R.g ∧ R.d*q.y = R.a*p.y+R.b*p.s+R.c

def det (p q r : Point) : Int :=
  (q.s-p.s)*(r.y-p.y) - (r.s-p.s)*(q.y-p.y)

theorem difference {R : Rule} {p q u v : Point} (hp : Maps R p u) (hq : Maps R q v) :
    v.s-u.s=q.s-p.s ∧ R.d*(v.y-u.y)=R.a*(q.y-p.y)+R.b*(q.s-p.s) := by
  unfold Maps at hp hq
  rw [Int.mul_sub,Int.mul_sub,Int.mul_sub]
  omega

theorem scale {R : Rule} {p q r u v w : Point} (hp : Maps R p u) (hq : Maps R q v)
    (hr : Maps R r w) : R.d*det u v w = R.a*det p q r := by
  obtain ⟨sq,yq⟩ := difference hp hq
  obtain ⟨sr,yr⟩ := difference hp hr
  unfold det
  rw [sq,sr,Int.mul_sub,Int.mul_left_comm R.d,yr,Int.mul_left_comm R.d,yq,
    Int.mul_add,Int.mul_add,Int.mul_sub R.a ((q.s-p.s)*(r.y-p.y)),
    Int.mul_left_comm (q.s-p.s) R.a,Int.mul_left_comm (r.s-p.s) R.a,
    Int.mul_left_comm (q.s-p.s) R.b,Int.mul_left_comm (r.s-p.s) R.b,
    Int.mul_comm (r.s-p.s) (q.s-p.s)]
  omega

/-- Abstract changes of signed areas, or of vertical differences when
the two initial S coordinates coincide. -/
inductive Steps (L : Int) : Nat → Int → Int → Prop where
  | nil (x : Int) : Steps L 0 x x
  | cons {n : Nat} {x y z a d : Int} (ha : a=L ∨ a= -L) (hd : d=1 ∨ d=3)
      (eq : d*y=a*x) (tail : Steps L n y z) : Steps L (n+1) x z

private theorem withoutThree {L : Int} (h : L=2 ∨ L=4) (n : Nat) (x y : Int)
    (eq : 3*y=L^n*x) : ∃ k : Int, y=L^n*k := by
  induction n generalizing x y with
  | zero => exact ⟨y,by simp⟩
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_comm (L^n) L,Int.mul_assoc] at eq
    have part : ∃ z, y=L*z ∧ 3*z=L^n*x := by
      rcases h with h|h
      · subst L
        exact ⟨y/2,by omega⟩
      · subst L
        exact ⟨y/4,by omega⟩
    obtain ⟨z,hz,zz⟩ := part
    obtain ⟨k,hk⟩ := ih x z zz
    exact ⟨k,by rw [hz,hk,Int.pow_succ,Int.mul_comm (L^n) L,Int.mul_assoc]⟩

theorem grows {L x y : Int} {n : Nat} (h : L=2 ∨ L=4) (p : Steps L n x y)
    (i : Nat) (u : Int) (hu : x=L^i*u) : ∃ v : Int, y=L^(i+n)*v := by
  induction p generalizing i u with
  | nil => exact ⟨u,by simpa using hu⟩
  | @cons n x y z a d ha hd eq t ih =>
    have hv : ∃ v : Int, d*y=L^(i+1)*v := by
      rw [hu] at eq
      rcases ha with h1|h1
      · refine ⟨u,?_⟩
        rw [eq,h1,Int.pow_succ,Int.mul_comm (L^i) L,Int.mul_assoc]
      · refine ⟨-u,?_⟩
        rw [eq,h1,Int.pow_succ,Int.mul_comm (L^i) L,Int.mul_assoc,Int.neg_mul,
          Int.mul_neg,Int.mul_neg]
    obtain ⟨v,hv⟩ := hv
    have hy : ∃ w : Int, y=L^(i+1)*w := by
      rcases hd with e|e
      · rw [e,Int.one_mul] at hv
        exact ⟨v,hv⟩
      · rw [e] at hv
        exact withoutThree h _ v y hv
    obtain ⟨w,hw⟩ := hy
    rw [show i+(n+1)=i+1+n by omega]
    exact ih _ w hw

private theorem back {L x y : Int} {n : Nat} (h : L=2 ∨ L=4)
    (p : Steps L n x y) (hy : y=0) : x=0 := by
  induction p with
  | nil => exact hy
  | @cons n x y z a d ha hd eq t ih =>
    rw [ih hy,Int.mul_zero] at eq
    rcases ha with a1|a1 <;> rw [a1] at eq <;>
      rcases h with b|b <;> rw [b] at eq <;> omega

theorem collinear {L x y : Int} {n : Nat} (h : L=2 ∨ L=4)
    (p : Steps L n x y) (small : -(L^n)<y ∧ y<L^n) : x=0 := by
  obtain ⟨v,hv⟩ := grows h p 0 x (by simp)
  rw [Nat.zero_add] at hv
  apply back h p
  have pos : 0 ≤ L^n := by omega
  by_cases hz : v=0
  · rw [hv,hz,Int.mul_zero]
  by_cases plus : 1≤v
  · have hh := Int.mul_le_mul_of_nonneg_left plus pos
    rw [Int.mul_one] at hh
    omega
  · have hh := Int.mul_le_mul_of_nonneg_left (show v≤ -1 by omega) pos
    rw [Int.mul_neg,Int.mul_one] at hh
    omega

#print axioms scale
#print axioms collinear

/-- An integer trace of the same list of affine maps. -/
def Trace (L : Int) (p : Point) (rules : List Rule) (q : Point) : Prop :=
  match rules with
  | [] => p=q
  | R::rest => (R.a=L ∨ R.a= -L) ∧ (R.d=1 ∨ R.d=3) ∧
        ∃ u, Maps R p u ∧ Trace L u rest q

theorem commonArea {L : Int} {p q r u v w : Point} {rules : List Rule}
    (h : L=2 ∨ L=4) (hp : Trace L p rules u) (hq : Trace L q rules v)
    (hr : Trace L r rules w)
    (limit : -(L^rules.length)<det u v w ∧ det u v w<L^rules.length) :
    det p q r=0 := by
  refine collinear h ?_ limit
  clear limit
  induction rules generalizing p q r with
  | nil =>
    simp only [Trace] at hp hq hr
    rw [hp,hq,hr]
    exact .nil _
  | cons R l ih =>
    simp only [Trace] at hp hq hr
    obtain ⟨ha,hd,_,pm,ps⟩ := hp
    obtain ⟨_,_,_,qm,qs⟩ := hq
    obtain ⟨_,_,_,rm,rs⟩ := hr
    exact .cons ha hd (scale pm qm rm) (ih ps qs rs)

theorem commonScale {L : Int} {p q u v : Point} {rules : List Rule}
    (h : L=2 ∨ L=4) (hp : Trace L p rules u) (hq : Trace L q rules v)
    (eq : q.s=p.s)
    (limit : -(L^rules.length)<v.y-u.y ∧ v.y-u.y<L^rules.length) :
    q.y=p.y := by
  suffices hs : Steps L rules.length (q.y-p.y) (v.y-u.y) by
    have := collinear h hs limit
    omega
  clear limit
  induction rules generalizing p q with
  | nil =>
    simp only [Trace] at hp hq
    rw [hp,hq]
    exact .nil _
  | cons R l ih =>
    simp only [Trace] at hp hq
    obtain ⟨ha,hd,x,pm,ps⟩ := hp
    obtain ⟨_,_,y,qm,qs⟩ := hq
    obtain ⟨e,g⟩ := difference pm qm
    rw [eq,Int.sub_self,Int.mul_zero,Int.add_zero] at g
    exact .cons ha hd g (ih ps qs (by omega))

#print axioms commonArea
#print axioms commonScale

end Late.Area
