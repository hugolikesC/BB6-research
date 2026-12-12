import Invariant

/- Beyond inductive certificates. Any safe semilinear set has arbitrarily
   late arbitrarily long gaps on every infinite positive guarded path.
   No assumption of closure on the sampled set. -/
namespace GapReview
open Ternary
abbrev Seq := Nat → Nat

def Often (P : Nat → Prop) : Prop := ∀ t, ∃ i, t ≤ i ∧ P i

theorem Often.map {P Q : Nat → Prop} (h : Often P) (f : ∀ i, P i → Q i) :
    Often Q := by
  intro t
  obtain ⟨i,le,p⟩ := h t
  exact ⟨i,le,f i p⟩

theorem Often.split {P Q : Nat → Prop} (h : Often (fun i => P i ∨ Q i)) :
    Often P ∨ Often Q := by
  by_cases w : Often P
  · exact .inl w
  unfold Often at w
  obtain ⟨t,late⟩ := Classical.not_forall.mp w
  right
  intro u
  obtain ⟨i,l,p⟩ := h (t+u)
  exact ⟨i,by omega,p.resolve_left (fun k => late ⟨i,by omega,k⟩)⟩

theorem Often.choose {P : Nat → Nat → Prop} {N : Nat}
    (h : Often (fun i => ∃ a, a ≤ N ∧ P i a)) :
    ∃ a, a ≤ N ∧ Often (fun i => P i a) := by
  induction N with
  | zero =>
    refine ⟨0,by omega,h.map ?_⟩
    rintro i ⟨a,l,p⟩
    rwa [← show a = 0 by omega]
  | succ N ih =>
    have k : Often (fun i => (∃ a, a ≤ N ∧ P i a) ∨ P i (N+1)) := by
      apply h.map
      rintro i ⟨a,l,p⟩
      by_cases e : a = N+1
      · exact .inr (e ▸ p)
      · exact .inl ⟨a,by omega,p⟩
    rcases k.split with k|k
    · obtain ⟨a,l,p⟩ := ih k
      exact ⟨a,by omega,p⟩
    · exact ⟨N+1,by omega,k⟩

def Close (x y a b R : Nat) := x*b ≤ y*a+R ∧ y*a ≤ x*b+R
def Thin (x y N : Nat) := ∃ a b, 0 < a+b ∧ a+b ≤ N ∧ Close x y a b N
def Limit (x y : Seq) (a b : Nat) := ∃ R, Often (fun i => Close (x i) (y i) a b R)

def AStep (x y : Seq) (i : Nat) :=
  x i > y i ∧ x (i+1) = x i-y i ∧ y (i+1) = 3*y i
def BStep (x y : Seq) (i : Nat) :=
  y i > x i+1 ∧ x (i+1) = 3*x i+1 ∧ y (i+1) = y i-x i
structure Track (x y : Seq) : Prop where
  pos : ∀ i, 0 < x i ∧ 0 < y i
  step : ∀ i, AStep x y i ∨ BStep x y i

theorem Track.size {x y : Seq} (o : Track x y) (i : Nat) : i ≤ x i + y i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have p := o.pos i
    have k := o.step i
    unfold AStep BStep at k
    omega

theorem Close.swap {x y a b R : Nat} (h : Close x y a b R) : Close y x b a R :=
  ⟨h.2,h.1⟩

theorem Thin.swap {x y N : Nat} (h : Thin x y N) : Thin y x N := by
  obtain ⟨a,b,p,l,c⟩ := h
  exact ⟨b,a,by omega,by omega,c.swap⟩

theorem Limit.swap {x y : Seq} {a b : Nat} (h : Limit x y a b) : Limit y x b a := by
  obtain ⟨R,h⟩ := h
  exact ⟨R,h.map (fun _ k => k.swap)⟩

theorem Limit.normal {x y : Seq} {a b : Nat} (h : Limit x y (3*a) (3*b)) :
    Limit x y a b := by
  obtain ⟨R,h⟩ := h
  refine ⟨R,h.map ?_⟩
  intro i k
  unfold Close at *
  rw [Nat.mul_left_comm (x i) 3,Nat.mul_left_comm (y i) 3] at k
  omega

theorem thin_limit {x y : Seq} {N : Nat} (h : ∀ i, Thin (x i) (y i) N) :
    ∃ a b, 0 < a+b ∧ Limit x y a b := by
  have w : Often (fun i => ∃ a, a ≤ N ∧ ∃ b, b ≤ N ∧
      0 < a+b ∧ Close (x i) (y i) a b N) := by
    intro t
    obtain ⟨a,b,p,q,k⟩ := h t
    exact ⟨t,by omega,a,by omega,b,by omega,p,k⟩
  obtain ⟨a,_,l⟩ := w.choose
  obtain ⟨b,_,m⟩ := l.choose
  obtain ⟨_,_,p,_⟩ := m 0
  exact ⟨a,b,p,N,m.map (fun _ k => k.2)⟩

-- If two bounded-width strips are not parallel, their common points
-- have bounded coordinate sum.
theorem cross {x y a b c d R N : Nat}
    (u : x*b ≤ y*a+R) (v : y*c ≤ x*d+N) (bad : a*d < b*c) :
    x ≤ R*c+N*a := by
  have h := Nat.mul_le_mul_right c u
  have k := Nat.mul_le_mul_right a v
  have w := Nat.mul_le_mul_left x bad
  rw [Nat.add_mul,Nat.mul_assoc x b c,Nat.mul_assoc y a c] at h
  rw [Nat.add_mul,Nat.mul_assoc y c a,Nat.mul_assoc x d a,
      Nat.mul_comm c a,Nat.mul_comm d a] at k
  rw [Nat.mul_succ] at w
  omega

theorem bounded {x y a b c d R N : Nat} (u : Close x y a b R) (v : Close x y c d N)
    (bad : a*d < b*c) : x+y ≤ R*(c+d)+N*(a+b) := by
  have h := cross u.1 v.2 bad
  have k := cross v.2 u.1 (show d*a < c*b by rw [Nat.mul_comm d, Nat.mul_comm c]; exact bad)
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem Limit.small {x y : Seq} {a b N : Nat} (h : Limit x y a b)
    (o : Track x y) (th : ∀ i, Thin (x i) (y i) N) :
    ∃ c d, 0 < c+d ∧ c+d ≤ N ∧ a*d = b*c := by
  obtain ⟨R,w⟩ := h
  obtain ⟨i,large,k⟩ := w (R*N+N*(a+b)+1)
  obtain ⟨c,d,p,q,g⟩ := th i
  refine ⟨c,d,p,q,?_⟩
  have s := o.size i
  have l := Nat.mul_le_mul_left R q
  by_cases t : a*d < b*c
  · have u := bounded k g t
    omega
  by_cases t' : c*b < d*a
  · have u := bounded g k t'
    omega
  rw [Nat.mul_comm c b,Nat.mul_comm d a] at t'
  omega

theorem side {x y a b R : Nat} (k : Close x y a b R)
    (g : y ≤ x) (large : 2*R < x+y) : b ≤ a := by
  apply Classical.byContradiction
  intro h
  have z := Nat.mul_le_mul_left x (show a+1 ≤ b by omega)
  rw [Nat.mul_succ] at z
  have p := Nat.mul_le_mul_right a g
  have q := k.1
  omega

theorem forward {x y a b R : Nat} (k : Close x y a b R)
    (g : y ≤ x) (ab : b ≤ a) :
    Close (x-y) (3*y) (a-b) (3*b) (3*R) := by
  have l := Nat.mul_le_mul_right b g
  have t := Nat.mul_le_mul_left y ab
  unfold Close at *
  rw [Nat.mul_left_comm (x-y) 3, Nat.mul_assoc 3 y, Nat.sub_mul x y b,Nat.mul_sub y a b]
  omega

theorem Limit.next {x y : Seq} {a b : Nat} (h : Limit x y a b) (o : Track x y) :
    (b ≤ a ∧ Limit x y (a-b) (3*b)) ∨ (a ≤ b ∧ Limit x y (3*a) (b-a)) := by
  obtain ⟨R,h⟩ := h
  have u : Often (fun i => (Close (x i) (y i) a b R ∧ AStep x y i) ∨
      (Close (x i) (y i) a b R ∧ BStep x y i)) := by
    apply h.map
    intro i c
    rcases o.step i with g|g
    · exact .inl ⟨c,g⟩
    · exact .inr ⟨c,g⟩
  rcases u.split with f|f
  · obtain ⟨i,t,c,g,_⟩ := f (2*R+1)
    have s := o.size i
    have ab := side c (by omega) (by omega)
    refine .inl ⟨ab,3*R,?_⟩
    intro n
    obtain ⟨j,l,e,k,p,q⟩ := f n
    exact ⟨j+1,by omega,by dsimp only; rw [p,q]; exact forward e (by omega) ab⟩
  · obtain ⟨i,t,c,g,_⟩ := f (2*R+1)
    have s := o.size i
    have ab := side c.swap (by omega) (by omega)
    refine .inr ⟨ab,3*R+(b-a),?_⟩
    intro n
    obtain ⟨j,l,e,k,p,q⟩ := f n
    have F := (forward e.swap (by omega) ab).swap
    refine ⟨j+1,by omega,?_⟩
    dsimp only
    rw [p,q]
    unfold Close at F ⊢
    rw [Nat.add_mul,Nat.one_mul]
    omega
-- At an axis the small coordinate would take arbitrarily large bounded
-- values infinitely often, while thinness forces those values to be ≤ N.
theorem no_axis {x y : Seq} {N a : Nat} (p : 0 < a) (h : Limit x y a 0)
    (size : ∀ i, i ≤ x i + y i)
    (th : ∀ i, Thin (x i) (y i) N)
    (rise : ∀ i, y i + 1 < x i → y i < y (i+1) ∧ y (i+1) ≤ 3*y i+1) : False := by
  have climb (t : Nat) : ∃ R, Often (fun i => t ≤ y i ∧ y i ≤ R) := by
    induction t with
    | zero =>
      obtain ⟨R,h⟩ := h
      refine ⟨R,h.map ?_⟩
      intro i k
      have l := k.2
      rw [Nat.mul_zero,Nat.zero_add] at l
      have z := Nat.mul_le_mul_left (y i) p
      rw [Nat.mul_one] at z
      omega
    | succ t ih =>
      obtain ⟨R,f⟩ := ih
      refine ⟨3*R+1,?_⟩
      intro u
      obtain ⟨i,l,g,k⟩ := f (u+2*R+2)
      have s := size i
      have e := rise i (by omega)
      exact ⟨i+1,by omega,by dsimp only; omega⟩
  obtain ⟨R,f⟩ := climb (N+1)
  obtain ⟨i,large,g,k⟩ := f (R*N+N+R+1)
  obtain ⟨c,d,r,l,u,v⟩ := th i
  have s := size i
  by_cases z : d = 0
  · rw [z,Nat.mul_zero] at v
    have j := Nat.mul_le_mul_left (y i) (by omega : 1 ≤ c)
    rw [Nat.mul_one] at j
    omega
  · have j := Nat.mul_le_mul_left (x i) (by omega : 1 ≤ d)
    rw [Nat.mul_one] at j
    have m := Nat.mul_le_mul k (show c ≤ N by omega)
    omega

theorem grow {x y : Seq} {N : Nat} (o : Track x y) (th : ∀ i, Thin (x i) (y i) N)
    (n : Nat) {a b L : Nat} (h : Limit x y a b)
    (p : 0 < a) (q : 0 < b) (ne : a%3 ≠ b%3) (ht : Height a b L) : L+n ≤ N := by
  induction n generalizing a b L with
  | zero =>
    obtain ⟨c,d,r,l,e⟩ := h.small o th
    have u := ht c d r e
    omega
  | succ n ih =>
    rcases h.next o with ⟨le,h'⟩|⟨le,h'⟩
    · have r := ih h' (by omega) (by omega) (by omega) (ht.grow q (by omega) ne)
      omega
    · have r := ih h' (by omega) (by omega) (by omega)
            (ht.swap.grow p (by omega) (Ne.symm ne)).swap
      omega

theorem no_thin {x y : Seq} {N : Nat} (o : Track x y)
    (th : ∀ i, Thin (x i) (y i) N) : False := by
  have horiz {a : Nat} (p : 0 < a) (h : Limit x y a 0) : False := by
    refine no_axis p h o.size th ?_
    intro i gt
    have s := o.pos i
    have k := o.step i
    unfold AStep BStep at k
    omega
  have vert {b : Nat} (p : 0 < b) (h : Limit x y 0 b) : False := by
    refine no_axis p h.swap (fun i => by have s := o.size i; omega) (fun i => (th i).swap) ?_
    intro i gt
    have k := o.step i
    unfold AStep BStep at k
    omega
  obtain ⟨a,b,pos,h⟩ := thin_limit th
  suffices hno : ∀ t a b, a+b ≤ t → 0 < a+b → Limit x y a b → False from
    hno (a+b) a b (by omega) pos h
  intro t
  induction t with
  | zero => intro _ _ _ _; omega
  | succ t ih =>
    intro u v le p z
    by_cases az : u = 0
    · subst u; exact vert (by omega) z
    by_cases bz : v = 0
    · subst v; exact horiz (by omega) z
    by_cases same : u%3 = v%3
    · rcases z.next o with ⟨ab,r⟩|⟨ab,r⟩
      · rw [show u-v = 3*((u-v)/3) by omega] at r
        exact ih _ _ (by omega) (by omega) r.normal
      · rw [show v-u = 3*((v-u)/3) by omega] at r
        exact ih _ _ (by omega) (by omega) r.normal
    · have bad := grow o th N z (by omega) (by omega) same (L:=1) (fun _ _ hp _ => hp)
      omega
-- Pull a sampled strip back one step. Translation in B costs at most N.
theorem preimage {x y : Seq} {i N : Nat} (o : Track x y)
    (h : Thin (x (i+1)) (y (i+1)) N) : Thin (x i) (y i) (3*N) := by
  obtain ⟨a,b,p,l,c⟩ := h
  unfold Close at c
  rcases o.step i with ⟨g,f,k⟩|⟨g,f,k⟩
  · rw [f,k,Nat.sub_mul, Nat.mul_assoc] at c
    have m := Nat.mul_le_mul_right b (Nat.le_of_lt g)
    refine ⟨3*a+b,b,by omega,by omega,?_⟩
    unfold Close
    rw [Nat.mul_add,Nat.mul_left_comm (y i) 3]
    omega
  · rw [f,k,Nat.sub_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at c
    have m := Nat.mul_le_mul_right a (show x i ≤ y i by omega)
    refine ⟨a,a+3*b,by omega,by omega,?_⟩
    unfold Close
    rw [Nat.mul_add,Nat.mul_left_comm (x i) 3]
    omega

theorem back {x y : Seq} {S : Region} {N : Nat} (o : Track x y) (bound : Narrow S N)
    (L : Nat) : ∃ D, ∀ i j, j ≤ L → S (x (i+j)) (y (i+j)) → Thin (x i) (y i) D := by
  induction L with
  | zero =>
    refine ⟨N,?_⟩
    intro i j h w
    have j0 : j = 0 := by omega
    subst j
    exact bound _ _ w
  | succ L ih =>
    obtain ⟨D,h⟩ := ih
    refine ⟨3*D,?_⟩
    intro i j l w
    cases j with
    | zero =>
      obtain ⟨a,b,p,u,r,s⟩ := h i 0 (by omega) w
      exact ⟨a,b,p,by omega,by unfold Close; omega⟩
    | succ j =>
      rw [show i+j.succ = i+1+j by omega] at w
      exact preimage o (h (i+1) j (by omega) w)

theorem Track.shift {x y : Seq} (o : Track x y) (t : Nat) :
    Track (fun i => x (t+i)) (fun i => y (t+i)) :=
  ⟨fun i => o.pos (t+i),fun i => o.step (t+i)⟩

theorem gaps {x y : Seq} {S : Region} (o : Track x y) (sem : Semi S) (safe : AllSafe S)
    (B L : Nat) : ∃ i, B ≤ i ∧ ∀ j, j ≤ L → ¬S (x (i+j)) (y (i+j)) := by
  obtain ⟨N,h⟩ := sem.narrow safe
  obtain ⟨D,m⟩ := back o h L
  apply Classical.byContradiction
  intro bad
  apply no_thin (N:=D) (o.shift B)
  intro i
  apply Classical.byContradiction
  intro h'
  exact bad ⟨B+i,by omega,fun j jL w => h' (m (B+i) j jL w)⟩

#print axioms no_thin
#print axioms gaps
end GapReview
