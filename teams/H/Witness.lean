import Exit

/- A closed certificate using the finite interpreter alone. Delay *all*
   borrow charges until the end of an outer countdown. -/
namespace Audit.Window
set_option autoImplicit false
set_option maxRecDepth 4096

structure Summary where
  h : Nat
  b : Nat
  t : Nat

def sequence : Nat → Nat → Nat → Summary
  | 0, h, b => ⟨h,b,0⟩
  | n+1, h, b =>
    let z := sequence n (h+3*b+5) (g b)
    ⟨z.h,z.b,63+4*h+3*b+burn b+z.t⟩

theorem countdown (k n h b : Nat) (w : Bits) (val : num w = n) :
    let s := sequence n h b
    ∃ z : Bits, num z = 0 ∧ z.length = w.length ∧
      Path (gate k w h b) (s.t + 12*(n-pop w)) (gate k z s.h s.b) := by
  induction n generalizing h b w with
  | zero =>
    simp only [sequence,Nat.zero_sub,Nat.mul_zero,Nat.add_zero]
    exact ⟨w,val,rfl,rfl⟩
  | succ n ih =>
    have pos : num w > 0 := by omega
    obtain ⟨e,l,p⟩ := decrement w pos
    obtain ⟨z,hz,lz,u⟩ := ih (h+3*b+5) (g b) (dec w) (by omega)
    have a := numeric w
    have c := numeric (dec w)
    dsimp only [sequence]
    exact ⟨z,hz,lz.trans l,((inc k w h b pos).join u).as (by omega)⟩

structure Seed where
  w : Bits
  x : Nat

def Seed.s (a : Seed) := sequence (num a.w) (3*a.x+2) (g a.x)
def Seed.q (a : Seed) := a.s.h/3
def Seed.next (a : Seed) : Seed := ⟨fresh a.w.length a.q, a.s.b⟩
def Seed.work (a : Seed) := a.s.t+12*(num a.w-pop a.w)
def Seed.again (a : Seed) := a.work+resetCost a.w.length a.q a.s.b
def Seed.stop (a : Seed) := a.work+endCost a.w.length a.q
def Seed.initial (a : Seed) (k : Nat) := gate k a.w (3*a.x+2) (g a.x)
def Seed.endF (a : Seed) := terminal a.w.length a.q a.s.b
def Seed.score (a : Seed) := a.w.length+a.q+3*a.s.b+16
def Seed.pos (a : Seed) : Int := 3*((a.w.length:Int)+a.q)+4

theorem mod_three (n h b : Nat) :
    (sequence n h b).h % 3 = (h+2*n)%3 := by
  induction n generalizing h b with
  | zero => simp [sequence]
  | succ n ih => simp only [sequence,ih]; omega

theorem parity (n h b : Nat) (odd : b%2=1) :
    (sequence n h b).h % 2 = h%2 := by
  induction n generalizing h b with
  | zero => rfl
  | succ n ih =>
    have b1 : g b%2=1 := by
      cases b with
      | zero => contradiction
      | succ b =>
        have h2 : 0 < 2^b := Nat.pow_pos (by decide)
        rw [g,Nat.pow_succ]
        omega
    simp only [sequence,ih _ _ b1]
    omega

theorem Seed.branch (a : Seed) : a.s.h%3=(2+2*num a.w)%3 := by
  unfold Seed.s
  rw [mod_three]
  omega

theorem Seed.cross (a : Seed) (k : Nat) (h : num a.w%3 = 1) :
    Path (a.initial (k+1)) a.again (a.next.initial k) := by
  obtain ⟨z,hz,lz,p⟩ := countdown (k+1) _ (3*a.x+2) (g a.x) a.w rfl
  change Path (a.initial (k+1)) a.work (gate (k+1) z a.s.h a.s.b) at p
  have e := a.branch
  rw [show a.s.h=3*a.q+1 by unfold Seed.q; omega] at p
  have s := reset k z a.q a.s.b hz
  rw [lz] at s
  exact p.join s

theorem Seed.finish (a : Seed) (h : num a.w%3 = 2) :
    Path (a.initial 1) a.stop a.endF := by
  obtain ⟨z,hz,lz,p⟩ := countdown 1 _ (3*a.x+2) (g a.x) a.w rfl
  change Path (a.initial 1) a.work (gate 1 z a.s.h a.s.b) at p
  have e := a.branch
  rw [show a.s.h=3*a.q by unfold Seed.q; omega] at p
  have s := halt z a.q a.s.b hz
  rw [lz] at s
  exact p.join s

theorem pow_mod (n : Nat) : (2^n)%3 = if n%2=0 then 1 else 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ]; split at ih <;> split <;> omega

theorem first_resets (a : Seed) (v : num a.w=7) (len : a.w.length=3) (x : a.x=6) :
    num a.next.w%3 = 1 ∧ a.next.w.length%2=0 := by
  have even : a.s.h%2=0 := by
    unfold Seed.s
    rw [x]
    exact parity _ 20 63 rfl
  have odd : a.q%2=1 := by
    have e := a.branch
    unfold Seed.q
    omega
  have pw := pow_mod a.q
  rw [if_neg (by omega)] at pw
  obtain ⟨p,l,_⟩ := fresh_info a.w.length a.q
  rw [len,show 2^(3+2)-1=31 by decide] at p
  unfold Seed.next
  dsimp only
  rw [len] at l ⊢
  omega

theorem last_residue (a : Seed) (len : a.w.length%2=0) :
    num a.next.w%3 = 2 := by
  obtain ⟨p,_,_⟩ := fresh_info a.w.length a.q
  have pw := pow_mod (a.w.length+2)
  rw [if_pos (by omega)] at pw
  have h : 0 < 2^(a.w.length+2) := Nat.pow_pos (by decide)
  have v := congrArg (fun n : Nat => n%3) p
  dsimp only at v
  rw [Nat.mul_mod,show (2^(a.w.length+2)-1)%3=0 by omega,Nat.mul_zero] at v
  unfold Seed.next
  dsimp only
  omega

def seed : Seed := ⟨fill 3,6⟩
scoped notation "second" => (Seed.next seed)
scoped notation "third" => (Seed.next (Seed.next seed))
scoped notation "Tally" => (27965 + Seed.again seed + Seed.again second + Seed.stop third)
scoped notation "Total" => (Seed.score third)
scoped notation "Place" => (Seed.pos third)

theorem witness : Path blankF Tally (third).endF := by
  have h : num (second).w%3 = 1 ∧ (second).w.length%2=0 := first_resets seed rfl rfl rfl
  have p : Path blankF 27965 (seed.initial 3) := start
  have r : Path (seed.initial 3) seed.again ((second).initial 2) := seed.cross 2 rfl
  have s : Path ((second).initial 2) (second).again ((third).initial 1) := (second).cross 1 h.1
  have z : num (third).w%3=2 := last_residue second h.2
  exact ((p.join r).join s).join ((third).finish z)

theorem summarize (n : Nat) (a : Seed) (p : Path blankF n a.endF) :
    First champ n ∧ Score (run champ n blank) a.score ∧
    (run champ n blank).p = a.pos ∧ view (run champ n blank) = decode a.endF := by
  obtain ⟨u,v⟩ := result a.w.length a.q a.s.b
  obtain ⟨f,c,d,s⟩ := complete p rfl
  unfold Seed.endF at c d
  rw [v] at c
  rw [u] at d
  exact ⟨f,c,by unfold Seed.pos; omega,s⟩

theorem exact :
    First champ Tally ∧ Score (run champ Tally blank) Total ∧
    (run champ Tally blank).p = Place ∧ view (run champ Tally blank) = decode (third).endF :=
  summarize Tally third witness

#print axioms witness
#print axioms exact
end Audit.Window
