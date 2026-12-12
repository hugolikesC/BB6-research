import Line468

/-!
Team B. Paths count only strict arithmetic moves, before contact with a diagonal.
False denotes A and true denotes B. See RESULT.md for the statements.
-/
namespace TeamB
open Ternary

abbrev Word := List Bool

inductive Path : Nat → Nat → Word → Nat → Nat → Prop
| stop (t d : Nat) (hd : d ≤ 1) : Path t (t+d) [] t d
| a {m n t d : Nat} {w : Word} (h : m > n)
    (p : Path (m-n) (3*n) w t d) : Path m n (false::w) t d
| b {m n t d : Nat} {w : Word} (h : n > m+1)
    (p : Path (3*m+1) (n-m) w t d) : Path m n (true::w) t d

variable {m n t d : Nat} {w : Word}

theorem toPath (h : ReachesDiagonal m n) : ∃ w t d, Path m n w t d := by
  induction h with
  | @stop m n h =>
    rcases h with h|h <;> subst n
    · exact ⟨[],m,0,.stop m 0 (by decide)⟩
    · exact ⟨[],m,1,.stop m 1 (by decide)⟩
  | left h _ ih =>
    obtain ⟨w,t,d,p⟩ := ih
    exact ⟨_,t,d,.a h p⟩
  | right h _ ih =>
    obtain ⟨w,t,d,p⟩ := ih
    exact ⟨_,t,d,.b h p⟩

theorem Path.reaches (p : Path m n w t d) : ReachesDiagonal m n := by
  induction p with
  | stop t d hd => exact .stop (by omega)
  | a h _ ih => exact .left h ih
  | b h _ ih => exact .right h ih

theorem Path.ends (p : Path m n w t d) (hm : 1 ≤ m) (hn : 2 ≤ n) :
    d ≤ 1 ∧ 1 ≤ t ∧ 2 ≤ t+d ∧ arRun (w.length + 2) (some (m,n)) = none := by
  induction p with
  | stop t d hd =>
    refine ⟨hd,hm,hn,?_⟩
    rw [List.length_nil, arRun, arStep, if_neg (by omega)]
    split <;> rw [arRun, arStep, if_pos (by omega)] <;> rfl
  | @a m n t d w h p ih =>
    have ⟨hd,ht,hs,he⟩ := ih (by omega) (by omega)
    refine ⟨hd,ht,hs,?_⟩
    rw [List.length_cons, show w.length + 1 + 2 = w.length + 2 + 1 by omega,
      arRun, arStep, if_neg (by omega), if_pos (by omega), he]
  | @b m n t d w h p ih =>
    have ⟨hd,ht,hs,he⟩ := ih (by omega) (by omega)
    refine ⟨hd,ht,hs,?_⟩
    rw [List.length_cons, show w.length + 1 + 2 = w.length + 2 + 1 by omega,
      arRun, arStep, if_neg (by omega), if_neg (by omega), he]

def H (m n : Nat) := 33*max m n + 43*min m n + 109

theorem boundA (h : m > n) : 33 * H (m-n) (3*n) ≤ 43 * H m n := by
  unfold H
  omega

theorem boundB (h : n > m+1) : 33 * H (3*m+1) (n-m) ≤ 43 * H m n := by
  unfold H
  omega

private theorem liftH {x y z i : Nat} (r : 33*x ≤ 43*y)
    (s : 33^i*z ≤ 43^i*x) : 33^(i+1)*z ≤ 43^(i+1)*y := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_assoc (43^i)]
  have u := Nat.mul_le_mul_right 33 s
  rw [Nat.mul_assoc (43^i), Nat.mul_comm x] at u
  exact Nat.le_trans u (Nat.mul_le_mul_left _ r)

theorem Path.growth (p : Path m n w t d) :
    33^w.length * H t (t+d) ≤ 43^w.length * H m n := by
  induction p with
  | stop => exact Nat.le_refl _
  | a h _ ih => exact liftH (boundA h) ih
  | b h _ ih => exact liftH (boundB h) ih

private theorem cut {k : Nat} (hk : 180 ≤ k) :
    (43^4)^k * 449^4 < ((33^4)*3)^k * 76^4 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero => decide +kernel
  | succ i ih =>
    rw [← Nat.add_assoc 180 i 1, Nat.pow_succ (43^4) (180+i), Nat.pow_succ (33^4*3) (180+i),
        Nat.mul_right_comm ((43^4)^(180+i)), Nat.mul_right_comm ((33^4*3)^(180+i))]
    exact Nat.mul_lt_mul_of_lt_of_le ih (by decide) (by decide)

theorem Path.quarter (p : Path m n w t d) (small : H m n ≤ 449)
    (late : 180 ≤ w.length) : t^4 < 3^w.length := by
  have h₀ : 76*t ≤ H t (t+d) := by unfold H; omega
  have h := Nat.le_trans (Nat.mul_le_mul_left _ h₀)
    (Nat.le_trans p.growth (Nat.mul_le_mul_left _ small))
  have hu := Nat.pow_le_pow_left h 4
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
      ← Nat.pow_mul 33, ← Nat.pow_mul 43, Nat.mul_comm w.length,
      Nat.pow_mul 33, Nat.pow_mul 43] at hu
  have hv := Nat.lt_of_le_of_lt hu (cut late)
  rw [Nat.mul_pow, Nat.mul_right_comm ((33^4)^w.length) (3^w.length),
    ← Nat.mul_assoc] at hv
  exact Nat.lt_of_mul_lt_mul_left hv

-- Kernel reduction on small, explicit starts. No external VM or native oracle.
set_option maxRecDepth 16000 in
theorem alive446 : arRun 181 (some (1,9)) ≠ none := by decide +kernel
set_option maxRecDepth 16000 in
theorem alive468 : arRun 181 (some (4,2)) ≠ none := by decide +kernel

theorem Path.late (p : Path m n w t d) (hm : 1 ≤ m) (hn : 2 ≤ n)
    (h : arRun 181 (some (m,n)) ≠ none) : 180 ≤ w.length := by
  have ⟨_,_,_,he⟩ := p.ends hm hn
  apply Classical.byContradiction
  intro hearly
  apply h
  rw [show 181 = w.length+2+(181-(w.length+2)) by omega, ar_add, he, ar_none]

def dir : Word → Nat × Nat
  | [] => (1,1)
  | false::w => (3*(dir w).1 + (dir w).2, (dir w).2)
  | true::w => ((dir w).1, (dir w).1 + 3*(dir w).2)

theorem unit (w : Word) : (dir w).1%3 = 1 ∧ (dir w).2%3 = 1 := by
  induction w with
  | nil => decide
  | cons j w ih => cases j <;> simp only [dir] <;> omega

private theorem reassoc (x y : Nat) : x*(3*y) = 3*(x*y) := Nat.mul_left_comm _ _ _

-- Scaled inverse relation. The affine constants drop out.
theorem Path.diffs (p : Path m n w t d) {M N T : Nat} (q : Path M N w T d) :
    3^w.length*m + (dir w).1*T = 3^w.length*M + (dir w).1*t ∧
    3^w.length*n + (dir w).2*T = 3^w.length*N + (dir w).2*t := by
  induction p generalizing M N T with
  | stop t d hd =>
    cases q
    simp only [dir, List.length_nil, Nat.pow_zero, Nat.one_mul]
    omega
  | @a m n t d w h p ih =>
    cases q with
    | a h' q =>
      have ⟨hx, hy⟩ := ih q
      rw [reassoc, reassoc] at hy
      have r := congrArg (fun z => 3^w.length*z) (Nat.sub_add_cancel (Nat.le_of_lt h))
      have s := congrArg (fun z => 3^w.length*z) (Nat.sub_add_cancel (Nat.le_of_lt h'))
      simp only [Nat.mul_add] at r s
      simp only [dir, List.length_cons, Nat.pow_succ, Nat.add_mul,
        Nat.mul_assoc, reassoc]
      constructor <;> omega
  | @b m n t d w h p ih =>
    cases q with
    | b h' q =>
      have ⟨hx, hy⟩ := ih q
      simp only [Nat.mul_add, Nat.mul_one, reassoc] at hx
      have r := congrArg (fun z => 3^w.length*z) (Nat.sub_add_cancel (by omega : m ≤ n))
      have s := congrArg (fun z => 3^w.length*z) (Nat.sub_add_cancel (by omega : M ≤ N))
      simp only [Nat.mul_add] at r s
      simp only [dir, List.length_cons, Nat.pow_succ, Nat.add_mul,
        Nat.mul_assoc, reassoc]
      constructor <;> omega

private theorem cancel3 {k a z : Nat} (ha : a%3 = 1) (h : 3^k ∣ a*z) :
    3^k ∣ z := by
  induction k generalizing z with
  | zero => exact Nat.one_dvd _
  | succ k ih =>
    obtain ⟨q,hq⟩ := h
    rw [Nat.pow_succ', Nat.mul_assoc] at hq
    have hz : z%3 = 0 := by
      have hmod : a*z%3 = 0 := by omega
      rw [Nat.mul_mod, ha, Nat.one_mul, Nat.mod_mod] at hmod
      exact hmod
    obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero hz
    rw [hu, Nat.mul_left_comm] at hq
    obtain ⟨v,hv⟩ := ih (z:=u) ⟨q,Nat.mul_left_cancel (by decide) hq⟩
    exact ⟨v, by rw [hu, hv, Nat.pow_succ', Nat.mul_assoc]⟩

theorem Path.residue (p : Path m n w t d) {M N T : Nat} (q : Path M N w T d) :
    3^w.length ∣ T - t := by
  have hx := (p.diffs q).1
  apply cancel3 (unit w).1
  rw [Nat.mul_sub, show (dir w).1*T - (dir w).1*t = 3^w.length*M - 3^w.length*m by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem Path.unique (p : Path m n w t d) {M N T : Nat} (q : Path M N w T d)
    (small : t < 3^w.length) (small' : T < 3^w.length) :
    t = T ∧ m = M ∧ n = N := by
  have e : t = T := by
    rcases Nat.lt_trichotomy t T with h|h|h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (p.residue q)
      omega
    · exact h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (q.residue p)
      omega
  subst T
  obtain ⟨hx,hy⟩ := p.diffs q
  have hp : 0 < 3^w.length := Nat.pow_pos (by decide)
  exact ⟨rfl, Nat.mul_left_cancel hp (by omega : 3^w.length*m = 3^w.length*M),
    Nat.mul_left_cancel hp (by omega : 3^w.length*n = 3^w.length*N)⟩

theorem Path.suffix (p : Path m n w t d) (j : Nat) : ∃ x y,
    Path x y (w.drop j) t d := by
  induction p generalizing j with
  | stop t d hd => exact ⟨t,t+d,by simp only [List.drop_nil]; exact .stop t d hd⟩
  | a h p ih =>
    cases j with
    | zero => exact ⟨_,_,.a h p⟩
    | succ j => exact ih j
  | b h p ih =>
    cases j with
    | zero => exact ⟨_,_,.b h p⟩
    | succ j => exact ih j

theorem fourth_lt {x k j : Nat} (hx : x^4 < 3^k) (hj : k ≤ 4*j) : x < 3^j := by
  have hh := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 3) hj)
  rw [Nat.mul_comm 4 j, Nat.pow_mul] at hh
  apply Nat.lt_of_not_ge
  intro h
  exact Nat.not_le_of_lt hh (Nat.pow_le_pow_left h 4)

def Restriction (m n : Nat) : Prop :=
  ∃ w t d, Path m n w t d ∧ 1 ≤ t ∧ d ≤ 1 ∧ 180 ≤ w.length ∧ t^4 < 3^w.length ∧
    ∀ i, w.length ≤ 4*(w.drop i).length →
      ∃ x y, Path x y (w.drop i) t d ∧ t < 3^(w.drop i).length ∧
        ∀ X Y T, Path X Y (w.drop i) T d → T < 3^(w.drop i).length →
          t = T ∧ x = X ∧ y = Y

theorem restricted (hm : 1 ≤ m) (hn : 2 ≤ n) (small : H m n ≤ 449)
    (live : arRun 181 (some (m,n)) ≠ none) : ReachesDiagonal m n ↔ Restriction m n := by
  constructor
  · intro h
    obtain ⟨w,t,d,p⟩ := toPath h
    have ⟨hd,ht,_,_⟩ := p.ends hm hn
    have hk := p.late hm hn live
    have hq := p.quarter small hk
    refine ⟨w,t,d,p,ht,hd,hk,hq,?_⟩
    intro i hi
    obtain ⟨x,y,s⟩ := p.suffix i
    have hb := fourth_lt hq hi
    exact ⟨x,y,s,hb, fun _ _ _ q h' => s.unique q hb h'⟩
  · rintro ⟨w,t,d,p,_⟩
    exact p.reaches

theorem line446 : Halts m446 blank ↔ Restriction 1 9 :=
  Line446.line446.trans (restricted (by decide) (by decide) (by decide) alive446)

theorem line468 : Halts m468 blank ↔ Restriction 4 2 :=
  Line468.line468.trans (restricted (by decide) (by decide) (by decide) alive468)

#print axioms TeamB.line446
#print axioms TeamB.line468
end TeamB
