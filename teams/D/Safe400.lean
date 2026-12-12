import Std

/-!
Line 400, 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA.
Half-tapes are infinite, with the nearest cell first. L scans immediately
left of the cut, R immediately right. The halt writes 1 and goes right.
-/
namespace D400

inductive State | A | B | C | D | E | F | H
open State
abbrev T := Nat → Bool
def push (b : Bool) (w : T) : T
  | 0 => b
  | n+1 => w n
def tail (w : T) : T := fun n => w (n+1)
def blank : T := fun _ => false
def o := push false
def i := push true
def a (w : T) := o (i w)
def b (w : T) := o (a w)
def t (w : T) := i (i (i w))
def d (w : T) := o (t w)
def e (w : T) := i (t w)
def z := a (a blank)
def rep : Nat → T → T
  | 0, w => w
  | n+1, w => a (rep n w)
def pairs : Nat → T → T
  | 0, w => w
  | n+1, w => i (i (pairs n w))
def sep (k : Nat) (w : T) := rep (2*k+2) (d w)
theorem oblank : o blank = blank := by funext n; cases n <;> rfl
theorem rep_add (n m : Nat) (w : T) :
    rep (n+m) w = rep n (rep m w) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [Nat.succ_add,rep,ih]; rfl
theorem pairs_add (n m : Nat) (w : T) :
    pairs (n+m) w = pairs n (pairs m w) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => rw [Nat.succ_add,pairs,ih]; rfl

inductive Cfg | L (s : State) (l r : T) | R (s : State) (l r : T)
open Cfg
def act (l r : T) : State → Bool → Cfg
  | A, false => R B (i l) r
  | A, true  => L C l (o r)
  | B, false => R C (i l) r
  | B, true  => R A (o l) r
  | C, false => L D l (i r)
  | C, true  => L A l (i r)
  | D, false => R E (i l) r
  | D, true  => L D l (i r)
  | E, false => R H (i l) r
  | E, true  => R F (i l) r
  | F, false => R D (o l) r
  | F, true  => R A (i l) r
  | H, v     => R H l (push v r)
def step : Cfg → Cfg
  | L H l r => L H l r
  | R H l r => R H l r
  | L s l r => act (tail l) r s (l 0)
  | R s l r => act l (tail r) s (r 0)
def run : Nat → Cfg → Cfg
  | 0, c => c
  | n+1, c => run n (step c)
theorem cat (n m : Nat) (c : Cfg) : run (n+m) c = run m (run n c) := by
  induction n generalizing c with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add, run, ih]; rfl
def halted : Cfg → Prop
  | L H _ _ | R H _ _ => True
  | _ => False
theorem stuck (n : Nat) {c : Cfg} (hc : halted c) : run n c = c := by
  have hs : step c = c := by
    cases c with
    | L s l r => cases s <;> simp_all [halted,step]
    | R s l r => cases s <;> simp_all [halted,step]
  induction n with
  | zero => rfl
  | succ n ih => rw [run, hs, ih]
theorem safe_to {n : Nat} {c : Cfg} (hc : ¬ halted (run n c)) :
    ∀ k ≤ n, ¬halted (run k c) := by
  intro k hk h
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  apply hc
  rw [hm,cat,stuck m h]
  exact h

inductive Out | c (w : T) | u (w : T) | v (w : T)
open Out
def finish (l : T) : Out → Cfg
  | c w => L C l w
  | u w => L A l (i w)
  | v w => L D l (i (i w))
def Ret (w : T) (p : Out) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∀ l, run n (R A l w) = finish l p
theorem ret_safe {w p} (h : Ret w p) :
    ∃ n : Nat, 0 < n ∧ ∀ l, run n (R A l w) = finish l p ∧
      ∀ k ≤ n, ¬halted (run k (R A l w)) := by
  obtain ⟨n,hn,hh⟩ := h
  refine ⟨n,hn,fun l => ⟨hh l,safe_to ?_⟩⟩
  rw [hh]
  cases p <;> simp [finish,halted]

def left : Out → Out
  | c w => u w
  | u w => c (a w)
  | v w => v (i w)
def four (p : Out) := left (left (left (left p)))

/-- From A reading an initial 01 the leading two steps put 10 to
the left of A (nearest symbol last). These are the three exits. -/
inductive G : Out → Out → Prop
  | cv (w : T) : G (c w) (v w)
  | ux {w : T} {p : Out} : Ret (a w) p → G (u w) (left p)
  | vx {w : T} {p : Out} : Ret w p → G (v w) (four p)

theorem r1 (w) : Ret (i w) (c (o w)) := ⟨1,by decide,fun _ => rfl⟩
theorem r000 (w) : Ret (o (o (o w))) (v (i w)) := ⟨5,by decide,fun _ => rfl⟩
theorem r001 (w) : Ret (b w) (u (a w)) := ⟨5,by decide,fun _ => rfl⟩
theorem ra {w p q} (h : Ret w p) (hg : G p q) : Ret (a w) q := by
  obtain ⟨n,hn,ih⟩ := h
  cases hg with
  | cv y =>
    refine ⟨2+n+2,by omega,fun l => ?_⟩
    rw [cat,cat]
    change run 2 (run n (R A (o (i l)) w)) = _
    rw [ih]
    rfl
  | @ux y r hr =>
    obtain ⟨m,hm,mh⟩ := hr
    refine ⟨2+n+m+1,by omega,fun l => ?_⟩
    rw [cat,cat,cat]
    change run 1 (run m (run n (R A (o (i l)) w))) = _
    rw [ih]
    -- The cut lies directly before the 0 of 01.
    have same : run m (finish (o (i l)) (u y)) = finish (i l) r := by
      cases m with
      | zero => omega
      | succ m => exact mh _
    rw [same]
    cases r <;> rfl
  | @vx y r hr =>
    obtain ⟨m,hm,mh⟩ := hr
    refine ⟨2+n+3+m+4,by omega,fun l => ?_⟩
    rw [cat,cat,cat,cat]
    change run 4 (run m (run 3 (run n (R A (o (i l)) w)))) = _
    rw [ih]
    change run 4 (run m (R A (e l) y)) = _
    rw [mh]
    cases r <;> rfl

def Carry (w y : T) := Ret (a w) (v y)
def Shift (w y : T) := Ret (a (o w)) (v (i y))
theorem carry1 (w) : Carry (i w) (o w) := ra (r1 w) (.cv _)
theorem carryE (w) : Carry (e w) (d w) := carry1 _
theorem carryD {w y} (h : Carry w y) : Carry (d w) (e y) :=
  ra (carry1 (i w)) (.vx h)
theorem shiftT {w y} (h : Carry w y) : Shift (t w) (t y) := carryD h
theorem shiftA {w y} (h : Carry (a w) y) : Shift (a w) y :=
  ra (r001 w) (.ux h)
theorem base : Ret blank (v (i blank)) := by
  have h := r000 blank
  simp only [oblank] at h
  exact h
theorem carryZ : Carry z (e z) := by
  have h := r1 blank
  rw [oblank] at h
  have h' : Ret (a blank) (c z) := ra base (.vx h)
  exact ra (ra h' (.cv _)) (.vx (ra h' (.cv _)))

/-- Pow R k is exactly 2^k successive R moves. -/
def Pow (R : T → T → Prop) : Nat → T → T → Prop
  | 0, w, y => R w y
  | k+1, w, y => ∃ r, Pow R k w r ∧ Pow R k r y
def Total (R : T → T → Prop) (P : T → Prop) :=
  ∀ w, P w → ∃ y, R w y ∧ P y
theorem totalPow {R P} (h : Total R P) (k : Nat) : Total (Pow R k) P := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro w hw
    obtain ⟨u,hu,h1⟩ := ih w hw
    obtain ⟨y,hy,h2⟩ := ih u h1
    exact ⟨y,⟨u,hu,hy⟩,h2⟩
theorem liftPow {R S : T → T → Prop} {F : T → T}
    (h : ∀ {w y}, R w y → S (F w) (F y))
    {k w y} (h1 : Pow R k w y) : Pow S k (F w) (F y) := by
  induction k generalizing w y with
  | zero => exact h h1
  | succ k ih =>
    obtain ⟨r,hr,hy⟩ := h1
    exact ⟨F r,ih hr,ih hy⟩

/-- Exact doubling. No syntactic assumption about the suffix. -/
theorem boost {k w y} (h : Pow Shift k w y) :
    Ret (rep (2*k+2) (o w)) (c (rep (2*k+2) (o y))) := by
  induction k generalizing w y with
  | zero => exact ra h (.vx (r1 y))
  | succ k ih =>
    obtain ⟨r,hr,hy⟩ := h
    rw [Nat.mul_succ]
    exact ra (ra (ih hr) (.cv _)) (.vx (ih hy))

theorem carrySep {k w y} (h : Pow Carry k w y) :
    Carry (sep k w) (sep k y) :=
  ra (boost (liftPow (F:=t) (fun h => shiftT h) h)) (.cv _)

/-- After a collision a terminal may have extra 01 pairs.
Their first carry creates an ordinary separator. -/
def full : Nat → T
  | 0 => z
  | k+1 => e (full k)
def extra (k : Nat) := rep (2*k+2) z
theorem highPow {k w y} (h : Pow Carry k w y) :
    Pow Carry (k+1) (e w) (e y) := by
  induction k generalizing w y with
  | zero => exact ⟨_,carryE _,carryD h⟩
  | succ k ih =>
    obtain ⟨r,hr,hy⟩ := h
    exact ⟨_,ih hr,ih hy⟩
theorem fullPow (k : Nat) : Pow Carry k (full k) (full (k+1)) := by
  induction k with
  | zero => exact carryZ
  | succ _ ih => exact highPow ih
theorem sepRet {k w y} (h : Pow Carry k w y) : Ret (sep k w) (c (sep k y)) :=
  boost (liftPow (F:=t) (fun h => shiftT h) h)
theorem extraRet (k : Nat) : Ret (extra k) (c (sep k (full k))) := by
  induction k with
  | zero => exact ra carryZ (.vx (r1 (t z)))
  | succ k ih =>
    have hh := ra (ra ih (.cv _)) (.vx (sepRet (fullPow k)))
    unfold extra sep
    rw [Nat.mul_succ]
    exact hh
theorem extraCarry (k : Nat) : Carry (extra k) (sep k (full k)) :=
  ra (extraRet _) (.cv _)

inductive Level (P : T → Prop) : T → Prop
  | tail : Level P z
  | low {w} : Level P w → Level P (d w)
  | high {w} : Level P w → Level P (e w)
  | block (k : Nat) {w} : P w → Level P (sep k w)
  | long (k : Nat) : P (full k) → Level P (extra k)
theorem levelTotal {P} (hp : Total Carry P) : Total Carry (Level P) := by
  intro w hw
  induction hw with
  | tail => exact ⟨_,carryZ,.high .tail⟩
  | low _ ih =>
    obtain ⟨y,hy,hh⟩ := ih
    exact ⟨_,carryD hy,.high hh⟩
  | high h _ => exact ⟨_,carryE _,.low h⟩
  | block k h =>
    obtain ⟨y,hy,hh⟩ := totalPow hp k _ h
    exact ⟨_,carrySep hy,.block k hh⟩
  | long k h => exact ⟨_,extraCarry k,.block k h⟩
def Word : Nat → T → Prop
  | 0 => Level (fun _ => False)
  | j+1 => Level (Word j)
def Normal (w : T) := ∃ j, Word j w
theorem wordTotal (n : Nat) : Total Carry (Word n) := by
  induction n with
  | zero => exact levelTotal (fun _ h => False.elim h)
  | succ _ ih => exact levelTotal ih
theorem normalTotal : Total Carry Normal := by
  rintro w ⟨j,h⟩
  obtain ⟨y,hy,hh⟩ := wordTotal j w h
  exact ⟨_,hy,j,hh⟩
theorem nz : Normal z := ⟨0,Level.tail⟩
theorem nd {w} (h : Normal w) : Normal (d w) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,by cases j <;> exact Level.low h⟩
theorem ne {w} (h : Normal w) : Normal (e w) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,by cases j <;> exact Level.high h⟩
theorem ns (k : Nat) {w} (h : Normal w) : Normal (sep k w) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j+1,Level.block k h⟩
theorem nfull (k : Nat) : Normal (full k) := by
  induction k with
  | zero => exact nz
  | succ _ ih => exact ne ih
theorem nextra (k : Nat) : Normal (extra k) := by
  obtain ⟨j,h⟩ := nfull k
  exact ⟨j+1,Level.long k h⟩
theorem decomp {w} (h : Normal w) :
    w=z ∨ (∃ y, Normal y ∧ w=d y) ∨ (∃ y, Normal y ∧ w=e y) ∨
    (∃ k y, Normal y ∧ w=sep k y) ∨ (∃ k, w=extra k) := by
  obtain ⟨j,h⟩ := h
  cases j with
  | zero =>
    cases h with
    | tail => exact Or.inl rfl
    | low h => exact Or.inr (Or.inl ⟨_,⟨0,h⟩,rfl⟩)
    | high h => exact Or.inr (Or.inr (Or.inl ⟨_,⟨0,h⟩,rfl⟩))
    | block _ h => exact False.elim h
    | long _ h => exact False.elim h
  | succ j =>
    cases h with
    | tail => exact Or.inl rfl
    | low h => exact Or.inr (Or.inl ⟨_,⟨j+1,h⟩,rfl⟩)
    | high h => exact Or.inr (Or.inr (Or.inl ⟨_,⟨j+1,h⟩,rfl⟩))
    | block k h => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,_,⟨j,h⟩,rfl⟩)))
    | long k _ => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k,rfl⟩)))

/-- An arbitrary bit may occur after any number of low or high digits.
The suffix following that bit must be a normal word. -/
inductive Mixed : T → Prop
  | bit (j : Bool) {w} : Normal w → Mixed (push j w)
  | low {w} : Mixed w → Mixed (d w)
  | high {w} : Mixed w → Mixed (e w)

theorem zeroA {w} (h : Normal (a w)) : ∃ y, Carry (o (a w)) y ∧ Mixed y := by
  obtain ⟨y,hy,hh⟩ := normalTotal _ h
  exact ⟨_,shiftA hy,.bit true hh⟩
theorem zeroNormal {w} (h : Normal w) : ∃ y, Carry (o w) y ∧ Mixed y := by
  rcases decomp h with rfl|⟨y,hy,rfl⟩|⟨y,hy,rfl⟩|⟨k,y,hy,rfl⟩|⟨k,rfl⟩
  · exact zeroA nz
  · exact zeroA (nd hy)
  · exact ⟨_,carryD (carry1 y),.high (.bit false hy)⟩
  · exact zeroA (ns k hy)
  · exact zeroA (nextra k)
theorem mixedTotal : Total Carry Mixed := by
  intro w hw
  induction hw with
  | bit j h =>
    cases j with
    | false => exact zeroNormal h
    | true => exact ⟨_,carry1 _,.bit false h⟩
  | low _ ih =>
    obtain ⟨y,hy,hh⟩ := ih
    exact ⟨_,carryD hy,.high hh⟩
  | high h _ => exact ⟨_,carryE _,.low h⟩

/-- A zero is implicit on the left. Restoring it produces either
a low digit with a mixed tail or a 0 followed by a separator. -/
inductive Range : T → Prop
  | shifted {w} : Mixed w → Range (t w)
  | block (k : Nat) {w} : Normal w → Range (sep k w)
theorem shiftBlock (k : Nat) {w} (h : Normal w) :
    ∃ y, Shift (sep k w) y ∧ Range y := by
  obtain ⟨y,hy,hh⟩ := totalPow normalTotal k w h
  exact ⟨_,shiftA (carrySep hy),.block k hh⟩
theorem shiftNormal {w} (h : Normal w) : ∃ y, Shift w y ∧ Range y := by
  rcases decomp h with rfl|⟨y,hy,rfl⟩|⟨y,hy,rfl⟩|⟨k,y,hy,rfl⟩|⟨k,rfl⟩
  · exact ⟨_,shiftA carryZ,.shifted (.bit true nz)⟩
  · obtain ⟨u,hu,hh⟩ := normalTotal y hy
    exact ⟨_,shiftA (carryD hu),.shifted (.bit true hh)⟩
  · exact ⟨_,shiftT (carry1 y),.shifted (.bit false hy)⟩
  · exact shiftBlock k hy
  · exact ⟨_,shiftA (extraCarry k),.block k (nfull k)⟩
theorem rangeTotal : Total Shift Range := by
  intro w hw
  cases hw with
  | shifted h =>
    obtain ⟨y,hy,hh⟩ := mixedTotal _ h
    exact ⟨_,shiftT hy,.shifted hh⟩
  | block k h => exact shiftBlock k h
theorem shiftPow (k : Nat) {w} (h : Normal w) :
    ∃ y, Pow Shift k w y ∧ Range y := by
  induction k with
  | zero => exact shiftNormal h
  | succ k ih =>
    obtain ⟨r,hr,hr'⟩ := ih
    obtain ⟨y,hy,hh⟩ := totalPow rangeTotal k r hr'
    exact ⟨_,⟨r,hr,hy⟩,hh⟩

def edge := finish blank
def Walk (p q : Out) :=
  ∃ n, 0 < n ∧ run n (edge p) = edge q
theorem walk_safe {p q} (h : Walk p q) :
    ∃ n, 0 < n ∧ run n (edge p) = edge q ∧ ∀ j ≤ n, ¬halted (run j (edge p)) := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨n,hn,h,safe_to ?_⟩
  rw [h]
  cases q <;> simp [halted,edge,finish]
theorem Walk.trans {p q r} (h : Walk p q) (h' : Walk q r) : Walk p r := by
  obtain ⟨n,hn,h⟩ := h
  obtain ⟨m,_,h'⟩ := h'
  exact ⟨n+m,by omega,by rw [cat,h,h']⟩
theorem start : run 5 (R A blank blank) = edge (v (i blank)) :=
  rfl

theorem runA0 {n : Nat} (hn : 0 < n) (l w : T) :
    run n (finish (o l) (u w)) = run n (R A l (a w)) := by
  cases n with
  | zero => omega
  | succ n => rfl
theorem edgeA {w p} (h : Ret (a w) p) : Walk (u w) p := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨n,hn,?_⟩
  change run n (finish blank (u w)) = finish blank p
  exact (congrArg (fun l => run n (finish l (u w))) oblank.symm).trans
    ((runA0 hn _ _).trans (h _))
theorem edgeD {w y} (h : Ret w (c y)) : Walk (v w) (u (a y)) := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨3+n+3,by omega,?_⟩
  rw [cat,cat]
  change run 3 (run n (R A (t blank) w)) = _
  rw [h]
  rfl

theorem scan (n : Nat) (l w : T) :
    run (4*n) (R F l (rep n w)) = R F (pairs n l) w := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,cat]
    change run (4*n) (R F (i (i l)) (rep n w)) = _
    rw [ih,show pairs n (i (i l)) = pairs (n+1) l from (pairs_add n 1 l).symm]
theorem crossA (n : Nat) (l w : T) :
    run (2*n) (finish (pairs n l) (u w)) = finish l (u (rep n w)) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,cat]
    change run (2*n) (finish (pairs n l) (u (a w))) = _
    rw [ih,show rep n (a w) = rep (n+1) w from (rep_add n 1 w).symm]
theorem crossC (n : Nat) (l w : T) :
    run (2*n) (finish (pairs n l) (c w)) = finish l (c (rep n w)) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,cat]
    change run (2*n) (finish (pairs n l) (c (a w))) = _
    rw [ih,show rep n (a w) = rep (n+1) w from (rep_add n 1 w).symm]

theorem enter (n : Nat) (w : T) :
    run (3+4*n) (edge (c (rep n w))) = R F (pairs (n+1) blank) w := by
  rw [cat]
  change run (4*n) (R F (i (i blank)) (rep n w)) = _
  rw [scan,show pairs n (i (i blank)) = pairs (n+1) blank from (pairs_add n 1 _).symm]
theorem edgeC (n : Nat) (w : T) :
    Walk (c (rep n (d w))) (u (rep (n+2) (o w))) := by
  refine ⟨(3+4*n)+7+2*(n+2),by omega,?_⟩
  rw [cat,cat,enter]
  exact crossA _ _ _
theorem edgeB (n j : Nat) {w y : T} (h : Ret (rep (j+2) (o w)) (c y)) :
    Walk (c (rep n (o (rep j (d w))))) (c (rep (n+1) y)) := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨(3+4*n)+3+4*j+3+2*(j+1)+m+2*(n+1),by omega,?_⟩
  rw [cat,cat,cat,cat,cat,cat,enter]
  rw [show rep j (d w) = a (rep j (i (i w))) from (rep_add j 1 _).symm]
  change run (2*(n+1)) (run m (run (2*(j+1)) (run 3
    (run (4*j) (R F (i (i (o (pairs (n+1) blank)))) (rep j (i (i w)))))))) = _
  rw [scan,show pairs j (i (i (o (pairs (n+1) blank)))) =
      pairs (j+1) (o (pairs (n+1) blank)) from (pairs_add j 1 _).symm]
  change run (2*(n+1)) (run m (run (2*(j+1))
    (finish (pairs (j+1) (o (pairs (n+1) blank))) (u (o w))))) = _
  rw [crossA,runA0 hm]
  change run (2*(n+1)) (run m (R A (pairs (n+1) blank) (rep (j+2) (o w)))) = _
  rw [h,crossC]
  rfl

theorem oddWalk {k w y} (h : Pow Shift (k+1) w y) :
    Walk (c (rep (2*k+1) (d w))) (c (rep (2*k+4) (o y))) := by
  apply (edgeC _ _).trans
  apply edgeA
  have hb := boost h
  rw [Nat.mul_succ] at hb
  exact hb
theorem evenWalk {k w y} (h : Pow Shift (k+2) w y) :
    Walk (c (rep (2*k) (d w))) (c (rep (2*k+4) (o y))) := by
  obtain ⟨r,⟨q,h1,h2⟩,h3⟩ := h
  apply (edgeC _ _).trans
  apply (edgeA (ra (boost h1) (.cv _))).trans
  apply (edgeD (boost h2)).trans
  apply edgeA
  have hb := boost h3
  rw [Nat.mul_succ] at hb
  exact hb
theorem blockWalk (n : Nat) {k w y} (h : Pow Shift (k+1) w y) :
    Walk (c (rep n (o (sep k w)))) (c (rep (n+2*k+5) (o y))) := by
  have hb := boost h
  rw [Nat.mul_succ] at hb
  have he := edgeB n (2*k+2) hb
  rw [← rep_add,show n+1+(2*k+2+2) = n+2*k+5 by omega] at he
  exact he


def height (n : Nat) := n/2 + if n%2=0 then 2 else 1
def newLength (n : Nat) := 2*(n/2)+4
theorem lengthBound (n : Nat) : n+3 ≤ newLength n := by unfold newLength; omega
theorem eraWalk (n : Nat) {w y} (h : Pow Shift (height n) w y) :
    Walk (c (rep n (d w))) (c (rep (newLength n) (o y))) := by
  let j := n/2
  have heq : newLength n = 2*j+4 := rfl
  rw [heq]
  unfold height at h
  by_cases he : n%2=0
  · rw [if_pos he] at h
    have hn : n = 2*j := by omega
    rw [hn]
    exact evenWalk h
  · rw [if_neg he] at h
    have hn : n = 2*j+1 := by omega
    rw [hn]
    exact oddWalk h

/-- Every ordinary suffix of a low digit yields a strictly longer
leading string of 01 pairs and a controlled one-bit shift. -/
theorem safeEra (n : Nat) {w} (h : Normal w) :
    ∃ y, Pow Shift (height n) w y ∧ Range y ∧
      Walk (c (rep n (d w))) (c (rep (newLength n) (o y))) := by
  obtain ⟨y,hy,hh⟩ := shiftPow (height n) h
  exact ⟨_,hy,hh,eraWalk n hy⟩
theorem safeBlock (n k : Nat) {w} (h : Normal w) :
    ∃ y, Pow Shift (k+1) w y ∧ Range y ∧
      Walk (c (rep n (o (sep k w)))) (c (rep (n+2*k+5) (o y))) := by
  obtain ⟨y,hy,hh⟩ := shiftPow (k+1) h
  exact ⟨_,hy,hh,blockWalk n hy⟩

/- A string of arbitrarily many leading separators can be discharged
completely. The continuation here can be either the first era or the
preceding separator followed by its accumulated path. -/
def Clear (w : T) :=
  ∀ (p : Out) (n j : Nat),
    (∀ y, Pow Shift j w y → Walk p (c (rep n (o y)))) →
    ∃ m y, n ≤ m ∧ Mixed y ∧ Walk p (c (rep m (d y)))

theorem clearBit {w y} (hs : Shift w (t y)) (hm : Mixed y) : Clear w := by
  intro p n j hw
  have he : ∃ z, Pow Shift j w (t z) ∧ Mixed z := by
    clear hw
    induction j with
    | zero => exact ⟨_,hs,hm⟩
    | succ j ih =>
      obtain ⟨r,hr,hh⟩ := ih
      obtain ⟨z,hz,hz'⟩ := totalPow mixedTotal j r hh
      exact ⟨_,⟨_,hr,liftPow (F:=t) (fun h => shiftT h) hz⟩,hz'⟩
  obtain ⟨z,hz,hz'⟩ := he
  exact ⟨n,z,Nat.le_refl _,hz',hw _ hz⟩

theorem clearIntoBlock {P} (hg : Total Carry P) (hc : ∀ w, P w → Clear w)
    (k : Nat) {w r} (h : P r) (hs : Shift w (sep k r)) : Clear w := by
  intro p n j hw
  have hh : Total (fun r y => Shift (sep k r) (sep k y)) P := by
    intro r hr
    obtain ⟨y,hy,hy'⟩ := totalPow hg k r hr
    exact ⟨_,shiftA (carrySep hy),hy'⟩
  have hh' : ∃ u, Pow Shift j w (sep k u) ∧ P u := by
    clear hw
    induction j with
    | zero => exact ⟨_,hs,h⟩
    | succ j ih =>
      obtain ⟨u,hu,hu'⟩ := ih
      obtain ⟨y,hy,hy'⟩ := totalPow hh j u hu'
      exact ⟨_,⟨_,hu,liftPow (F:=sep k) (fun h => h) hy⟩,hy'⟩
  obtain ⟨u,hu,hu'⟩ := hh'
  have h0 := hw _ hu
  obtain ⟨m,y,hm,hy,he⟩ := hc u hu' p (n+2*k+5) (k+1)
    (fun _ h => h0.trans (blockWalk _ h))
  exact ⟨m,y,by omega,hy,he⟩

theorem clearLevel {P} (hg : Total Carry P) (hc : ∀ w, P w → Clear w)
    (hn : ∀ w, Level P w → Normal w) : ∀ w, Level P w → Clear w := by
  intro w hw
  cases hw with
  | tail => exact clearBit (shiftA carryZ) (.bit true nz)
  | low h =>
    obtain ⟨r,hr,hr'⟩ := normalTotal _ (hn _ h)
    exact clearBit (shiftA (carryD hr)) (.bit true hr')
  | high h => exact clearBit (shiftT (carry1 _)) (.bit false (hn _ h))
  | block k h =>
    obtain ⟨y,hy,hy'⟩ := totalPow hg k _ h
    exact clearIntoBlock hg hc k hy' (shiftA (carrySep hy))
  | long k h => exact clearIntoBlock hg hc k h (shiftA (extraCarry k))
theorem clearNormal {w} (h : Normal w) : Clear w := by
  obtain ⟨j,h⟩ := h
  induction j generalizing w with
  | zero =>
    exact clearLevel (P:=fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)
      (fun _ h => ⟨0,h⟩) w h
  | succ j ih =>
    exact clearLevel (wordTotal j) (fun _ h => ih h) (fun _ h => ⟨j+1,h⟩) w h

/-- Complete the low-digit era and consume all resulting leading
separators. At the next low digit the suffix is mixed. -/
theorem clearEra (n : Nat) {w} (h : Normal w) :
    ∃ m y, n+3 ≤ m ∧ Mixed y ∧
      Walk (c (rep n (d w))) (c (rep m (d y))) := by
  obtain ⟨m,y,hm,hy,hw⟩ := clearNormal h (c (rep n (d w))) (newLength n)
    (height n) (fun _ h => eraWalk n h)
  exact ⟨m,y,Nat.le_trans (lengthBound _) hm,hy,hw⟩

/-- Uniform adjacent-cell exits of the same input are unique.
For a hypothetical time difference j, choose j ones on the left.
After the earlier exit every one of those j steps moves left, leaving
a blank left half instead of the original nonempty prefix. -/
def stretch : Nat → T
  | 0 => blank
  | j+1 => i (stretch j)
theorem crossed (j : Nat) (p : Out) :
    ∃ q, run j (finish (stretch j) p) = finish blank q := by
  induction j generalizing p with
  | zero => exact ⟨_,rfl⟩
  | succ j ih =>
    have he : step (finish (stretch (j+1)) p) = finish (stretch j) (left p) := by
      cases p <;> rfl
    rw [run,he]
    exact ih _
theorem ret_le {w n m p q}
    (h : ∀ l, run n (R A l w) = finish l p)
    (h' : ∀ l, run m (R A l w) = finish l q) : m ≤ n := by
  apply Nat.le_of_not_gt
  intro hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m by omega)
  have he := h' (stretch (j+1))
  rw [show m = n+(j+1) by omega,cat,h] at he
  obtain ⟨r,hr⟩ := crossed (j+1) p
  rw [hr] at he
  let leftBit := fun c => match c with
    | Cfg.L _ l _ | Cfg.R _ l _ => l 0
  have hb := congrArg leftBit he
  cases r <;> cases q <;> exact Bool.false_ne_true hb
theorem unique {w p q} (h : Ret w p) (h' : Ret w q) : p = q := by
  obtain ⟨n,_,hn⟩ := h
  obtain ⟨m,_,hm⟩ := h'
  have he := Nat.le_antisymm (ret_le hm hn) (ret_le hn hm)
  subst m
  have hv := (hn blank).symm.trans (hm blank)
  have strip : ∀ x y : T, i x = i y → x=y :=
    fun x y hx => funext (fun j => congrFun hx (j+1))
  cases p <;> cases q <;> simp only [finish,Cfg.L.injEq,Out.c.injEq,Out.u.injEq,Out.v.injEq,
    true_and, and_true,false_and,reduceCtorEq] at hv ⊢
  all_goals first | exact hv | exact strip _ _ hv | exact strip _ _ (strip _ _ hv) | contradiction

/- Two shifts. A collision returns C with a positive even run of 01
before a low digit or the original end. A successful shifted carry
returns D. These outcomes cannot coincide by the uniqueness lemma. -/
def aa (w : T) := a (a w)
inductive Pair : T → Prop
  | block (k : Nat) {w} : Normal w → Pair (sep k w)
  | long (k : Nat) : Pair (extra k)
theorem pairPlus {w} (h : Pair w) : Pair (aa w) := by
  cases h with
  | block k h =>
    have hh := Pair.block (k+1) h
    unfold sep at hh
    rw [Nat.mul_succ] at hh
    exact hh
  | long k =>
    have hh := Pair.long (k+1)
    unfold extra at hh
    rw [Nat.mul_succ] at hh
    exact hh

inductive Front : T → Prop
  | low {w} : Normal w → Front (d w)
  | block (k : Nat) {w} : Normal w → Front (sep k w)
theorem frontPair {w} (h : Front w) : Pair (aa w) := by
  cases h with
  | low h => exact Pair.block 0 h
  | block k h => exact pairPlus (.block k h)

def Deep (w : T) := Normal w ∧ ∃ y, Ret w (c y) ∧ Front y
theorem pairDeep {w} (h : Pair w) : Deep w := by
  cases h with
  | block k h =>
    obtain ⟨y,hy,hy'⟩ := totalPow normalTotal k _ h
    exact ⟨ns k h,_,sepRet hy,.block k hy'⟩
  | long k => exact ⟨nextra k,_,extraRet k,.block k (nfull k)⟩
theorem highDeep {w} (h : Normal w) : Deep (e w) :=
  ⟨ne h,_,r1 _,.low h⟩

/-- There are exactly j successful shifted carries on w, and the
next attempt returns C with right tape p. -/
inductive Contact : T → Nat → T → Prop
  | stop {w p} : Ret (a (o w)) (c p) → Pair p → Contact w 0 p
  | more {w u j p} : Shift w u → Contact u j p → Contact w (j+1) p

theorem contactUnique {w j p k q} (h : Contact w j p) (h' : Contact w k q) :
    j=k ∧ p=q := by
  induction h generalizing k q with
  | stop hr _ =>
    cases h' with
    | stop hs _ => exact ⟨rfl,Out.c.inj (unique hr hs)⟩
    | more hs _ => cases unique hr hs
  | more hs _ ih =>
    cases h' with
    | stop hr _ => cases unique hs hr
    | more ht hnext =>
      have hh := Out.v.inj (unique hs ht)
      have eq : ∀ x y : T, i x = i y → x=y :=
        fun _ _ h => funext (fun j => congrFun h (j+1))
      cases eq _ _ hh
      obtain ⟨h1,h2⟩ := ih hnext
      exact ⟨congrArg Nat.succ h1,h2⟩

theorem contactLift {w j p} (h : Contact w j p) :
    Contact (t (o w)) (2*j) (aa p) := by
  induction h with
  | stop hr hp =>
    exact .stop (ra (carry1 _) (.vx hr)) (pairPlus hp)
  | more hs _ ih =>
    rw [Nat.mul_succ]
    exact .more (shiftT hs) (.more (shiftT (carry1 _)) ih)

theorem contactHigh {w j p} (h : Contact w j p) :
    Contact (e w) (2*j+1) (aa p) :=
  .more (shiftT (carry1 _)) (contactLift h)
theorem contactLow {w y j p} (hg : Carry w y) (h : Contact y j p) :
    Contact (d w) (2*j+2) (aa p) :=
  .more (shiftA (carryD hg)) (contactHigh h)

def Meets (w : T) := ∃ j p, Contact w j p
theorem meetsHigh {w} (h : Meets w) : Meets (e w) := by
  obtain ⟨j,p,h⟩ := h
  exact ⟨_,_,contactHigh h⟩
theorem meetsLow {w y} (hg : Carry w y) (h : Meets y) : Meets (d w) := by
  obtain ⟨j,p,h⟩ := h
  exact ⟨_,_,contactLow hg h⟩

theorem meetZero {v} (h : Pair (aa (a v))) : Meets (o (a v)) :=
  ⟨_,_,.stop (ra (r000 (i v)) (.vx (r1 (i v)))) h⟩
theorem pairStep {w} (h : Pair w) : ∃ y, Ret w (c y) ∧ Pair y := by
  cases h with
  | block k h =>
    obtain ⟨r,hr,hr'⟩ := totalPow normalTotal k _ h
    exact ⟨_,sepRet hr,.block k hr'⟩
  | long k => exact ⟨_,extraRet k,.block k (nfull k)⟩
theorem meetOne {w} (h : Pair (aa w)) : Meets (i w) := by
  obtain ⟨_,hy,hp⟩ := pairStep h
  exact ⟨_,_,.stop hy hp⟩
theorem meetA {v} (h : Pair (aa (a v))) :
    Meets (i (a v)) ∧ Meets (o (a v)) := ⟨meetOne h,meetZero h⟩

theorem meetBits {w} (h : Normal w) : Meets (i w) ∧ Meets (o w) := by
  have level : ∀ P, (∀ w, Level P w → Normal w) → (∀ w, P w → Normal w) →
      ∀ w, Level P w → Meets (i w) ∧ Meets (o w) := by
    intro P hn hp w hw
    induction hw with
    | tail => exact meetA (.long 0)
    | low h _ => exact meetA (.block 0 (hn _ h))
    | high _ ih => exact ⟨meetsHigh ih.1,meetsLow (carry1 _) ih.2⟩
    | block k h => exact meetA (pairPlus (.block k (hp _ h)))
    | long k _ => exact meetA (pairPlus (.long k))
  obtain ⟨n,h⟩ := h
  cases n with
  | zero => exact level (fun _ => False) (fun _ h => ⟨0,h⟩) (fun _ h => h.elim) w h
  | succ n => exact level (Word n) (fun _ h => ⟨n+1,h⟩) (fun _ h => ⟨n,h⟩) w h

def Prepared (w : T) := Meets w ∧ ∃ y, Carry w y ∧ Meets y
theorem preparedZeroA {w} (h : Normal (a w)) : Prepared (o (a w)) := by
  obtain ⟨y,hy,hy'⟩ := normalTotal _ h
  exact ⟨(meetBits h).2,_,shiftA hy,(meetBits hy').1⟩
theorem preparedZero {w} (h : Normal w) : Prepared (o w) := by
  rcases decomp h with rfl|⟨y,hy,rfl⟩|⟨y,hy,rfl⟩|⟨k,y,hy,rfl⟩|⟨k,rfl⟩
  · exact preparedZeroA nz
  · exact preparedZeroA (nd hy)
  · exact ⟨(meetBits (ne hy)).2,_,carryD (carry1 y),meetsHigh (meetBits hy).2⟩
  · exact preparedZeroA (ns k hy)
  · exact preparedZeroA (nextra k)

/-- The extra conjunct for g(w) is essential when the next
higher digit is low. It makes induction on the prefix possible. -/
theorem eventualContact {w} (h : Mixed w) : Prepared w := by
  induction h with
  | bit j h =>
    cases j
    · exact preparedZero h
    · exact ⟨(meetBits h).1,_,carry1 _,(meetBits h).2⟩
  | low _ ih =>
    obtain ⟨_,y,hy,hh⟩ := ih
    exact ⟨meetsLow hy hh,_,carryD hy,meetsHigh hh⟩
  | high _ ih =>
    obtain ⟨hw,y,hy,hh⟩ := ih
    exact ⟨meetsHigh hw,_,carryE _,meetsLow hy hh⟩

/-- Follow the low k binary digits of the collision index from
least to most significant. A zero bit scans a complete aligned word.
A one bit contributes a high digit. -/
inductive Fold : Nat → Nat → T → T → Prop
  | base (p) : Fold 0 0 p p
  | low {k j p r y} : Fold k j p r → Ret r (c y) → Fold (k+1) j p (aa y)
  | high {k j p r} : Fold k j p r → Fold (k+1) (2^k+j) p (e r)

def During (k j : Nat) (w p : T) :=
  ∃ r, Fold k j p r ∧ Deep r ∧ Ret (rep (2*k+2) (o w)) (v r)
def After (k j : Nat) (w p : T) :=
  ∃ y, Pow Shift k w y ∧ Contact y (j-2^k) p
theorem splitAtPower (k : Nat) {w j p} (h : Contact w j p) :
    (j < 2^k → During k j w p) ∧ (2^k ≤ j → After k j w p) := by
  induction k generalizing w j with
  | zero =>
    cases h with
    | stop hr hp =>
      exact ⟨fun _ => ⟨_,.base _,pairDeep hp,ra hr (.cv _)⟩,fun h => by simp at h⟩
    | more hs ht =>
      constructor
      · intro h
        simp at h
      · intro _
        exact ⟨_,hs,by simpa using ht⟩
  | succ k ih =>
    rw [Nat.pow_succ]
    constructor
    · intro hj
      by_cases hl : j < 2^k
      · obtain ⟨r,hr,⟨_,y,hy,hy'⟩,hr'⟩ := (ih h).1 hl
        refine ⟨_,.low hr hy,pairDeep (frontPair hy'),?_⟩
        rw [Nat.mul_succ]
        exact ra (ra hr' (.vx hy)) (.cv _)
      · obtain ⟨u,hu,hu'⟩ := (ih h).2 (by omega)
        obtain ⟨r,hr,hr',hf⟩ := (ih hu').1 (by omega)
        refine ⟨e r,?_,highDeep hr'.1,?_⟩
        · have hs := Fold.high hr
          rwa [show 2^k+(j-2^k)=j by omega] at hs
        · rw [Nat.mul_succ]
          exact ra (ra (boost hu) (.cv _)) (.vx hf)
    · intro hj
      obtain ⟨u,hu,hu'⟩ := (ih h).2 (by omega)
      obtain ⟨y,hy,hy'⟩ := (ih hu').2 (by omega)
      refine ⟨_,⟨_,hu,hy⟩,?_⟩
      rwa [show j-2^(k+1) = j-2^k-2^k by rw [Nat.pow_succ]; omega]

theorem foldPair {k j p r} (h : Fold k j p r) (hp : Pair p) :
    Pair r ∨ ∃ y, Normal y ∧ r=e y := by
  induction h with
  | base => exact Or.inl hp
  | @low k j p r y _ hy ih =>
    have hd : Deep r := by
      rcases ih hp with h|⟨y,h,rfl⟩
      · exact pairDeep h
      · exact highDeep h
    obtain ⟨_,z,hz,hz'⟩ := hd
    cases Out.c.inj (unique hy hz)
    exact Or.inl (frontPair hz')
  | high _ ih =>
    rcases ih hp with h|⟨y,h,rfl⟩
    · exact Or.inr ⟨_,(pairDeep h).1,rfl⟩
    · exact Or.inr ⟨_,ne h,rfl⟩

theorem contactPair {w j p} (h : Contact w j p) : Pair p := by
  induction h with
  | stop _ h => exact h
  | more _ _ ih => exact ih

def Reset (q : Out) :=
  ∃ m w, 2 ≤ m ∧ Normal w ∧ Walk q (c (rep m (d w)))
theorem resetLow {q w} (h : Front w) (hs : Walk q (c (aa w))) : Reset q := by
  cases h with
  | low h => exact ⟨2,_,by decide,h,hs⟩
  | block j h => exact ⟨2*j+4,_,by omega,h,hs⟩

theorem frontStep {w} (h : Front w) :
    ∃ y, Front y ∧ Ret (aa w) (c (aa y)) := by
  cases h with
  | low h =>
    obtain ⟨y,hy,hy'⟩ := normalTotal _ h
    exact ⟨_,.low hy',sepRet (k:=0) hy⟩
  | block j h =>
    obtain ⟨y,hy,hy'⟩ := totalPow normalTotal (j+1) _ h
    have hh := sepRet hy
    unfold sep at hh
    rw [Nat.mul_succ] at hh
    exact ⟨_,.block j hy',hh⟩

theorem resetDeep {q r} (h : Deep r) (hs : Walk q (v r)) : Reset q := by
  obtain ⟨_,w,hr,hw⟩ := h
  have he := hs.trans (edgeD hr)
  obtain ⟨y,hf,hh⟩ := frontStep hw
  exact resetLow hf (he.trans (edgeA hh))

/-- In the even case, an early collision immediately returns to
a normal suffix. The exact fold also determines this successor. -/
theorem evenEarly {h j w p} (hc : Contact w j p) (hj : j < 2^h) :
    ∃ r y, Fold h j p r ∧ Ret r (c y) ∧ Front y ∧
      Walk (c (rep (2*h) (d w))) (c (aa y)) := by
  obtain ⟨r,hr,⟨_,y,hy,hy'⟩,hf⟩ := (splitAtPower h hc).1 hj
  exact ⟨r,y,hr,hy,hy',(edgeC _ _).trans (edgeA (ra hf (.vx hy)))⟩

theorem resetEven {h j w p} (hc : Contact w j p) (hj : j < 2^h) :
    Reset (c (rep (2*h) (d w))) := by
  obtain ⟨_,_,_,_,hy,he⟩ := evenEarly hc hj
  exact resetLow hy he
theorem resetOdd {h j w p} (hc : Contact w j p) (hj : j < 2^(h+1)) :
    Reset (c (rep (2*h+1) (d w))) := by
  obtain ⟨r,_,hr,hf⟩ := (splitAtPower _ hc).1 hj
  rw [Nat.mul_succ] at hf
  exact resetDeep hr ((edgeC _ _).trans (edgeA hf))

/-- Whenever the collision is in the first available batch of
shifted carries, this low digit renews the normal input condition. -/
def firstPower (n : Nat) := n/2+n%2
theorem renew {n j w p} (hc : Contact w j p) (hj : j < 2^firstPower n) :
    Reset (c (rep n (d w))) := by
  let h := n/2
  unfold firstPower at hj
  by_cases he : n%2=0
  · rw [he,Nat.add_zero] at hj
    rw [show n=2*h by omega]
    exact resetEven hc hj
  · rw [show n%2=1 by omega] at hj
    rw [show n=2*h+1 by omega]
    exact resetOdd hc hj


/- Connect the accelerated problem to the actual blank tape. -/
theorem edgeDD {w y} (h : Ret w (v y)) : Walk (v w) (v (t y)) := by
  obtain ⟨n,hn,h⟩ := h
  refine ⟨3+n+3,by omega,?_⟩
  rw [cat,cat]
  change run 3 (run n (R A (t blank) w)) = _
  rw [h]
  rfl

theorem toFirstBlock : Walk (v (i blank)) (c (aa (o (sep 0 (e z))))) := by
  have r1b := r1 blank
  rw [oblank] at r1b
  have ra0 : Ret (a blank) (c z) := ra base (.vx r1b)
  have rz : Ret z (v z) := ra ra0 (.cv _)
  have h5 : Ret (rep 3 (i z)) (v (i (sep 0 z))) := by
    have hz : Ret (o z) (u z) := r001 (a blank)
    exact ra (ra (carry1 z) (.vx hz)) (.ux (extraCarry 0))
  have h7 : Ret (aa (o (sep 0 z))) (c (aa (o (sep 0 (e z))))) :=
    boost (k:=0) (shiftA (carrySep (k:=0) carryZ))
  have e1 := edgeD r1b
  have e2 := e1.trans (edgeA rz)
  have e3 := e2.trans (edgeDD rz)
  have e4 := e3.trans (edgeD (r1 (i (i z))))
  have e5 := e4.trans (edgeA h5)
  have e6 := e5.trans (edgeD (r1 (sep 0 z)))
  exact e6.trans (edgeA h7)

theorem toFirstMix : Walk (v (i blank)) (c (rep 7 (d (e (i z))))) := by
  have hs : Pow Shift 1 (e z) (t (e (i z))) :=
    ⟨_,shiftT (carry1 z),shiftT (shiftA carryZ)⟩
  exact toFirstBlock.trans (blockWalk 2 (k:=0) hs)

def lows : Nat → T
  | 0 => z
  | j+1 => d (lows j)
theorem lowPow {k w y} (h : Pow Carry k w y) :
    Pow Carry (k+1) (d w) (d y) := by
  induction k generalizing w y with
  | zero => exact ⟨_,carryD h,carryE y⟩
  | succ k ih =>
    obtain ⟨r,hr,hy⟩ := h
    exact ⟨_,ih hr,ih hy⟩
theorem lowsPow (j : Nat) : Pow Carry (j+1) (lows j) (lows (j+1)) := by
  induction j with
  | zero => exact ⟨_,carryZ,carryE _⟩
  | succ _ ih => exact lowPow ih
theorem blockPow {j w y} (h : Pow Carry (j+1) w y) :
    Pow Carry j (sep 1 w) (sep 1 y) := by
  induction j generalizing w y with
  | zero => exact carrySep h
  | succ j ih =>
    obtain ⟨r,hr,hy⟩ := h
    exact ⟨_,ih hr,ih hy⟩
theorem nextLow (j : Nat) :
    Ret (sep j (sep 1 (lows j))) (c (sep j (sep 1 (lows (j+1))))) :=
  sepRet (blockPow (lowsPow _))

def seed := c (rep 8 (d (sep 1 (lows 4))))
theorem seedNormal : Normal (sep 1 (lows 4)) := ns _ (nd (nd (nd (nd nz))))
theorem enterSeed : Walk (v (i blank)) seed := by
  let w := e (i z)
  have h1 : Shift w (t (a z)) := shiftT (carry1 _)
  have h2 : Ret (a (o (t (a z)))) (c (sep 1 z)) :=
    ra (carry1 _) (.vx (extraRet 0))
  have f1 : Ret (rep 4 (o w)) (v (e (sep 1 z))) :=
    ra (ra (boost (k:=0) h1) (.cv _)) (.vx (ra h2 (.cv _)))
  have f2 : Ret (rep 6 (o w)) (v (sep 0 (sep 1 z))) :=
    ra (ra f1 (.vx (r1 (t (sep 1 z))))) (.cv _)
  have f3 : Ret (rep 8 (o w)) (v (sep 1 (sep 1 (lows 1)))) :=
    ra (ra f2 (.vx (nextLow 0))) (.cv _)
  have f4 : Ret (rep 10 (o w)) (v (sep 2 (sep 1 (lows 2)))) :=
    ra (ra f3 (.vx (nextLow 1))) (.cv _)
  have e9 := toFirstMix.trans (edgeC 7 w)
  have e10 := e9.trans (edgeA f4)
  have e11 := e10.trans (edgeD (nextLow 2))
  exact e11.trans (edgeA (nextLow 3))

theorem blankSeed : ∃ n, 0 < n ∧ run n (R A blank blank) = edge seed ∧
    ∀ j ≤ n, ¬halted (run j (R A blank blank)) := by
  obtain ⟨n,_,h⟩ := enterSeed
  have he : run (5+n) (R A blank blank) = edge seed := by rw [cat,start,h]
  refine ⟨5+n,by omega,he,safe_to ?_⟩
  rw [he]
  simp [seed,edge,finish,halted]

theorem finalBatch {h j w p} (hc : Contact w j p)
    (hj : 2^(h+1) ≤ j) (hk : j < 2^(h+2)) :
    Reset (c (rep (2*h) (d w))) := by
  obtain ⟨x,hx,hh⟩ := (splitAtPower (h+1) hc).2 hj
  obtain ⟨u,hu,hu'⟩ := hx
  obtain ⟨r,_,hr,hf⟩ := (splitAtPower (h+1) hh).1 (by
    rw [Nat.pow_succ] at hk
    omega)
  rw [Nat.mul_succ] at hf
  have h1 := (edgeC (2*h) w).trans (edgeA (ra (boost hu) (.cv _)))
  have h2 := h1.trans (edgeD (boost hu'))
  exact resetDeep hr (h2.trans (edgeA hf))

/-- A necessary exceptional case. On even inputs a second good interval
is available because the third call has the same form as an odd epoch. -/
def Late (m j : Nat) :=
  2^firstPower m ≤ j ∧ (m%2 = 1 ∨ j < 2^(m/2+1) ∨ 2^(m/2+2) ≤ j)
theorem renewOutside {n j w p} (hc : Contact w j p) (hl : ¬ Late n j) :
    Reset (c (rep n (d w))) := by
  by_cases he : j < 2^firstPower n
  · exact renew hc he
  · have hh : ¬(n%2=1 ∨ j < 2^(n/2+1) ∨ 2^(n/2+2) ≤ j) :=
      fun h => hl ⟨by omega,h⟩
    have hs := finalBatch (h:=n/2) hc (by omega) (by omega)
    rwa [show 2*(n/2)=n by omega] at hs

def init := R A blank blank
def Reach (q : Out) := ∃ n, run n init = edge q
def ExceptionSeen :=
  ∃ m w j p, 5 ≤ m ∧ Mixed w ∧ Reach (c (rep m (d w))) ∧ Contact w j p ∧ Late m j

theorem advance {q r} (h : Reach q) (hw : Walk q r) : Reach r := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,_,hm⟩ := hw
  exact ⟨n+m,by rw [cat,hn,hm]⟩
theorem noException (h : ¬ ExceptionSeen) :
    ∀ k, ∃ l n w, k ≤ l ∧ 2 ≤ n ∧ Normal w ∧ run l init = edge (c (rep n (d w))) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨m,_,hm,_⟩ := blankSeed
    exact ⟨m,8,_,Nat.zero_le _,by decide,seedNormal,hm⟩
  | succ k ih =>
    obtain ⟨l,n,w,hl,hn,hw,he⟩ := ih
    obtain ⟨m,y,hm,hy,h1⟩ := clearEra n hw
    obtain ⟨j,p,hc⟩ := (eventualContact hy).1
    have here := advance ⟨l,he⟩ h1
    have ok : ¬ Late m j := fun hh => h ⟨m,y,j,p,by omega,hy,here,hc,hh⟩
    obtain ⟨r,v,hr,hv,h2⟩ := renewOutside hc ok
    obtain ⟨t,ht,hu⟩ := h1.trans h2
    exact ⟨l+t,r,v,by omega,hr,hv,by rw [cat,he,hu]⟩

/-- If the actual machine halts, a reachable full mixed configuration
must violate the stated binary bound. This does not assert that
violation suffices for halting. -/
theorem haltRequiresLate {k} (hh : halted (run k init)) : ExceptionSeen := by
  apply Classical.byContradiction
  intro h
  obtain ⟨l,n,w,hl,_,_,he⟩ := noException h k
  have hn : ¬halted (run l init) := by rw [he]; simp [edge,finish,halted]
  exact safe_to hn k hl hh

#print axioms safeEra
#print axioms safeBlock
#print axioms clearEra
#print axioms eventualContact
#print axioms contactUnique
#print axioms splitAtPower
#print axioms renew
#print axioms blankSeed
#print axioms haltRequiresLate
end D400
