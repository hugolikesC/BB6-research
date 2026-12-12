import Orbit

/-! Unguarded integer ancestor depths, stronger terminal power test and
conditional classification, all proved from the raw blank-tape statements. -/
namespace TeamB
open Ternary

-- Endpoints with positive second coordinate have no negative predecessors.
-- Reversing A from (x,3y) gives (x+y,y), reversing B from (3x+1,y)
-- gives (x,x+y). We permit (0,y) and (x,1).
inductive Anc : Nat → Nat → Nat → Prop
| nil {x y} : Anc 0 x y
| a {i x y} (p : Anc i (x+y) y) : Anc (i+1) x (3*y)
| b {i x y} (p : Anc i x (x+y)) : Anc (i+1) (3*x+1) y

variable {m n t d i k f : Nat} {w : Word}

theorem Anc.shorter (a : Anc i m n) (hn : n ≥ 1) : i < m+n := by
  induction a with
  | nil => omega
  | a _ ih => specialize ih (by omega); omega
  | b _ ih => specialize ih (by omega); omega

theorem Path.undo (p : Path m n w t d) (q : Anc i m n) :
    Anc (i+w.length) t (t+d) := by
  induction p generalizing i with
  | stop => exact q
  | @a m n t d w h p ih =>
    rw [List.length_cons, show i+(w.length+1)=i+1+w.length by omega]
    apply ih
    apply Anc.a
    rwa [Nat.sub_add_cancel (by omega : n ≤ m)]
  | @b m n t d w h p ih =>
    rw [List.length_cons, show i+(w.length+1)=i+1+w.length by omega]
    apply ih
    apply Anc.b
    rwa [Nat.add_sub_of_le (by omega : m ≤ n)]

def search : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,x,y =>
    max (if y%3=0 then search fuel (x+y/3) (y/3) + 1 else 0)
        (if x%3=1 then search fuel (x/3) (x/3+y) + 1 else 0)

theorem search_sound (h : i ≤ search f m n) : Anc i m n := by
  induction f generalizing i m n with
  | zero =>
    rw [search] at h
    rw [show i=0 by omega]
    exact .nil
  | succ f ih =>
    cases i with
    | zero => exact .nil
    | succ i =>
      rw [search] at h
      have pick {a b c : Nat} (h0 : c ≤ max a b) : c ≤ a ∨ c ≤ b := by omega
      rcases pick h with ha|hb
      · by_cases hn : n%3=0
        · rw [if_pos hn] at ha
          have r := Anc.a (ih (Nat.le_of_succ_le_succ ha))
          rwa [show 3*(n/3)=n by omega] at r
        · rw [if_neg hn] at ha; omega
      · by_cases hm : m%3=1
        · rw [if_pos hm] at hb
          have r := Anc.b (ih (Nat.le_of_succ_le_succ hb))
          rwa [show 3*(m/3)+1=m by omega] at r
        · rw [if_neg hm] at hb; omega

theorem search_complete (q : Anc i m n) (hf : i ≤ f) : i ≤ search f m n := by
  induction q generalizing f with
  | nil => omega
  | @a j x y p ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [search, if_pos (by omega : 3*y%3=0), show 3*y/3=y by omega]
      have := ih (by omega : j ≤ f)
      omega
  | @b j x y p ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [search, if_pos (by omega : (3*x+1)%3=1), show (3*x+1)/3=x by omega]
      have := ih (by omega : j ≤ f)
      omega

def depth (t d : Nat) := search (t+(t+d)) t (t+d)

theorem depth_iff (ht : 0 < t) : i ≤ depth t d ↔ Anc i t (t+d) :=
  ⟨search_sound,fun a => search_complete a (Nat.le_of_lt (a.shorter (by omega)))⟩

theorem Path.depth_ge (p : Path m n w t d) (ht : 0 < t) :
    w.length ≤ depth t d := by
  have q := p.undo (i:=0) .nil
  rw [Nat.zero_add] at q
  exact (depth_iff ht).mpr q

-- Cut a legal path at a checkpoint reached by the sentinel evaluator.
theorem Path.after (p : Path m n w t d) (hm : 1 ≤ m) (hn : 2 ≤ n)
    {a b : Nat} (hi : i ≤ w.length) (hr : arRun i (some (m,n)) = some (a,b)) :
    ∃ v, Path a b v t d ∧ i+v.length = w.length := by
  induction p generalizing i with
  | stop t d hd =>
    have : i = 0 := by simpa using hi
    subst i
    rw [arRun] at hr
    cases hr
    exact ⟨[],.stop _ _ hd,rfl⟩
  | @a m n t d w h p ih =>
    cases i with
    | zero =>
      rw [arRun] at hr
      cases hr
      exact ⟨_,.a h p,by omega⟩
    | succ i =>
      rw [arRun, arStep, if_neg (by omega), if_pos (by omega)] at hr
      obtain ⟨v,q,hv⟩ := ih (by omega) (by omega) (Nat.le_of_succ_le_succ hi) hr
      exact ⟨v,q,by rw [List.length_cons]; omega⟩
  | @b m n t d w h p ih =>
    cases i with
    | zero =>
      rw [arRun] at hr
      cases hr
      exact ⟨_,.b h p,by omega⟩
    | succ i =>
      rw [arRun, arStep, if_neg (by omega), if_neg (by omega)] at hr
      obtain ⟨v,q,hv⟩ := ih (by omega) (by omega) (Nat.le_of_succ_le_succ hi) hr
      exact ⟨v,q,by rw [List.length_cons]; omega⟩

theorem Path.power (p : Path m n w t d)
    (hs : H m n ^ 83 < 76^83 * 3^i) : t^83 < 3^(20*w.length+i) := by
  have h₀ : 76*t ≤ H t (t+d) := by unfold H; omega
  have h := Nat.le_trans (Nat.mul_le_mul_left _ h₀) p.growth
  have hu := Nat.pow_le_pow_left h 83
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow,
      ← Nat.pow_mul 33, ← Nat.pow_mul 43, Nat.mul_comm w.length,
      Nat.pow_mul 33, Nat.pow_mul 43] at hu
  have hh : 43^83 ≤ 33^83 * 3^20 := by decide +kernel
  have hv := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hh w.length) hs
    (Nat.pow_pos (by decide))
  have hg := Nat.lt_of_le_of_lt hu hv
  rw [Nat.mul_pow, ← Nat.pow_mul 3, Nat.mul_assoc ((33^83)^w.length),
    Nat.mul_left_comm (3^(20*w.length)) (76^83), ← Nat.pow_add] at hg
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hg)

-- One extra congruence on a possible history. B is encoded by true.
def bs : Word → Nat
  | [] => 0
  | false::w => bs w
  | true::w => bs w + 1

theorem Path.phase (p : Path m n w t d) : (m + bs w + d)%3 = n%3 := by
  induction p with
  | stop t d hd => simp [bs]
  | a h p ih => rw [bs]; omega
  | b h p ih => rw [bs]; omega

theorem Path.strong (p : Path m n w t d) {a b : Nat}
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hl : 180 ≤ w.length)
    (hr : arRun 64 (some (m,n)) = some (a,b))
    (hs : H a b ^ 83 < 76^83 * 3^(20*64)) : t^83 < 3^(20*w.length) := by
  obtain ⟨v,q,hv⟩ := p.after hm hn (by omega) hr
  have hpow := q.power hs
  rwa [show 20*w.length=20*v.length+20*64 by omega]

def Exceptional (t d : Nat) := 2 ≤ t ∧ d ≤ 1 ∧ 180 ≤ depth t d ∧
    t^83 < 3^(20*depth t d)

theorem exceptional {a b : Nat} (p : Path m n w t d)
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hl : 180 ≤ w.length)
    (hr : arRun 64 (some (m,n)) = some (a,b))
    (hs : H a b ^ 83 < 76^83 * 3^(20*64)) : Exceptional t d := by
  have ⟨hd,ht,_,_⟩ := p.ends hm hn
  have hb := p.depth_ge ht
  have hpow := p.strong hm hn hl hr hs
  have hz : w.length < t+(t+d) := ((depth_iff ht).mp hb).shorter (by omega)
  refine ⟨by omega,hd,by omega,?_⟩
  exact Nat.lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide) (by omega))

set_option maxRecDepth 16000 in
theorem near229 : depth 229 1 = 17 ∧ 229^3 < 3^(depth 229 1) := by decide +kernel

set_option maxRecDepth 16000 in
theorem near2187 : depth (3^7) 0 = 27 := by decide +kernel

def Detailed (m n : Nat) : Prop :=
  ∃ t d w, Exceptional t d ∧ Path m n w t d ∧ (m + bs w + d)%3 = n%3 ∧
    180 ≤ w.length ∧ w.length ≤ depth t d ∧ t^83 < 3^(20*w.length) ∧
    ∀ i, 20*w.length ≤ 83*(w.drop i).length →
      ∃ x y, Path x y (w.drop i) t d ∧ t < 3^(w.drop i).length ∧
        ∀ X Y T, Path X Y (w.drop i) T d → T < 3^(w.drop i).length →
          t = T ∧ x = X ∧ y = Y

theorem detailed {a b : Nat} (p : Path m n w t d)
    (hm : 1 ≤ m) (hn : 2 ≤ n) (hl : 180 ≤ w.length)
    (hr : arRun 64 (some (m,n)) = some (a,b))
    (hs : H a b ^ 83 < 76^83 * 3^(20*64)) : Detailed m n := by
  have he := exceptional p hm hn hl hr hs
  have hh := p.strong hm hn hl hr hs
  have ht := he.1
  refine ⟨t,d,w,he,p,p.phase,hl,p.depth_ge (by omega),hh,?_⟩
  intro i hi
  obtain ⟨x,y,s⟩ := p.suffix i
  have hb : t < 3^(w.drop i).length := by
    have h := Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide : 0 < 3) hi)
    rw [Nat.mul_comm 83, Nat.pow_mul] at h
    exact Nat.lt_of_not_ge (fun r => Nat.not_le_of_lt h (Nat.pow_le_pow_left r 83))
  exact ⟨x,y,s,hb, fun _ _ _ q h' => s.unique q hb h'⟩

set_option maxRecDepth 16000 in
theorem detailed446 (h : Halts m446 blank) : Detailed 1 9 := by
  obtain ⟨w,t,d,p,_,_,hl,_⟩ := line446.mp h
  exact detailed (a:=22441323) (b:=2952480) p (by decide) (by decide) hl
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 16000 in
theorem detailed468 (h : Halts m468 blank) : Detailed 4 2 := by
  obtain ⟨w,t,d,p,_,_,hl,_⟩ := line468.mp h
  exact detailed (a:=1274217) (b:=4917369) p (by decide) (by decide) hl
    (by decide +kernel) (by decide +kernel)

theorem obstruction446 (h : Halts m446 blank) : ∃ t d, Exceptional t d := by
  obtain ⟨t,d,_,he,_⟩ := detailed446 h
  exact ⟨t,d,he⟩

theorem obstruction468 (h : Halts m468 blank) : ∃ t d, Exceptional t d := by
  obtain ⟨t,d,_,he,_⟩ := detailed468 h
  exact ⟨t,d,he⟩

theorem sufficient (bound : ∀ t d, 2 ≤ t → d ≤ 1 → 180 ≤ depth t d →
    3^(20*depth t d) ≤ t^83) : ¬ Halts m446 blank ∧ ¬ Halts m468 blank := by
  have no : ¬ ∃ t d, Exceptional t d := by
    rintro ⟨t,d,ht,hd,hk,e⟩
    exact Nat.not_lt_of_le (bound t d ht hd hk) e
  exact ⟨fun h => no (obstruction446 h),fun h => no (obstruction468 h)⟩

#print axioms TeamB.Path.phase
#print axioms TeamB.Path.strong
#print axioms TeamB.depth_iff
#print axioms TeamB.near229
#print axioms TeamB.near2187
#print axioms TeamB.detailed446
#print axioms TeamB.detailed468
#print axioms TeamB.obstruction446
#print axioms TeamB.obstruction468
#print axioms TeamB.sufficient
end TeamB
