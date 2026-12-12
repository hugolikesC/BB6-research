import Timed

/- Equivalence between blank-tape halting and hitting a gate. No claim that
   either particular orbit hits one. All time witnesses come from Timed. -/
namespace Late
open Q
set_option maxHeartbeats 800000
def Halts (p : Program) (a : Cfg) : Prop := ∃ t, (run p t a).q = Z

variable {S : Type}
def Valid (p : Program) (c : S → Cfg) (a : Cfg) : Option S → Prop
  | none => ∃ t z, First p a t z
  | some y => ∃ t, 0 < t ∧ Goes p t a (c y)

theorem Valid.add {p : Program} {c : S → Cfg} {a b : Cfg}
    {y : Option S} {i : Nat} (h : Goes p i a b) (hb : b.q ≠ Z)
    (v : Valid p c b y) : Valid p c a y := by
  cases y with
  | none =>
    obtain ⟨t,z,g,hz,safe⟩ := v
    refine ⟨i+t,z,h.more g,hz,?_⟩
    intro j hj
    by_cases hj' : j ≤ i
    · exact h.safe hb j hj'
    obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    rw [he,join,h.eq]
    exact safe d (by omega)
  | some y =>
    obtain ⟨n,hn,g⟩ := v
    exact ⟨i+n,by omega,h.more g⟩

inductive Hit (f : S → Option S) : S → Prop
  | stop {x} (e : f x = none) : Hit f x
  | prev {x y} (e : f x = some y) (next : Hit f y) : Hit f x

theorem iff_hit {p : Program} {c : S → Cfg} {f : S → Option S}
    (valid : ∀ x, Valid p c (c x) (f x)) (live : ∀ x, (c x).q ≠ Z)
    (x : S) : Halts p (c x) ↔ Hit f x := by
  constructor
  · rintro ⟨t,h⟩
    induction t using Nat.strongRecOn generalizing x with
    | ind t ih =>
      cases e : f x with
      | none => exact .stop e
      | some y =>
        have hxy := valid x
        rw [e] at hxy
        obtain ⟨i,hi,g⟩ := hxy
        have lt : i < t := Nat.lt_of_not_ge fun hle => g.safe (live y) t hle h
        obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
        rw [he,join,g.eq] at h
        exact .prev e (ih d (by omega) y h)
  · intro h
    induction h with
    | @stop x e =>
      have hx := valid x
      rw [e] at hx
      obtain ⟨t,z,g,hz,_⟩ := hx
      exact ⟨t,by rw [g.eq,hz]⟩
    | @prev x y e _ ih =>
      have hx := valid x
      rw [e] at hx
      obtain ⟨i,_,g⟩ := hx
      obtain ⟨t,ht⟩ := ih
      exact ⟨i+t,by rw [join,g.eq,ht]⟩

theorem start_iff {p : Program} {c : S → Cfg} {f : S → Option S} {x : S}
    {t : Nat} (g : Goes p t blank (c x))
    (valid : ∀ x, Valid p c (c x) (f x)) (live : ∀ u, (c u).q ≠ Z) :
    Halts p blank ↔ Hit f x := by
  rw [← iff_hit valid live x]
  constructor
  · rintro ⟨i,h⟩
    have lt : t < i := Nat.lt_of_not_ge fun e => g.safe (live x) i e h
    obtain ⟨d,he⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    rw [he,join,g.eq] at h
    exact ⟨d,h⟩
  · rintro ⟨i,h⟩
    exact ⟨t+i,by rw [join,g.eq,h]⟩

namespace M32
-- The order here is m,k,b as in the math, not the order in the C++ logs.
abbrev State := Nat × Nat × Nat
def enc : State → Cfg | (m,k,b) => X m k b
def finish : Nat → Nat → Nat → Option State
  | m,k,0 => some (m+1,0,2*k+2)
  | 0,k,1 => some (2*k+3,0,2)
  | 0,k,b+2 => some (2*k+2,1,b)
  | 1,0,b+1 => some (0,0,b+3)
  | 1,k+1,1 => some (2*k+7,0,2)
  | 1,k+1,b+2 => some (2*k+6,1,b)
  | 2,0,1 => some (0,1,0)
  | 2,0,_+2 => none
  | 2,1,b+1 => some (0,1,b+1)
  | 2,k+2,1 => some (2*k+7,0,2)
  | 2,k+2,b+2 => some (2*k+6,1,b)
  | m+3,k,b+1 => some (m,k+2,b)
def next : State → Option State
  | (m,k,b) =>
    let t := min (m/3) b
    finish (m-3*t) (k+2*t) (b-t)
theorem localValid (m k b : Nat) : Valid tm enc (X m k b) (finish m k b) := by
  match m,k,b with
  | m,k,0 => rw [finish]; exact ⟨4*k+3,by omega,empty m k⟩
  | 0,k,1 => exact ⟨4*k+7,by omega,zero1 k⟩
  | 0,k,b+2 => exact ⟨4*k+8,by omega,zero2 k b⟩
  | 1,0,b+1 => exact ⟨4,by decide,one0 b⟩
  | 1,k+1,1 => exact ⟨4*(k+1)+33,by omega,one1 k⟩
  | 1,k+1,b+2 => exact ⟨4*(k+1)+34,by omega,one2 k b⟩
  | 2,0,1 => exact ⟨8,by decide,two01⟩
  | 2,0,b+2 => exact ⟨8,_,gate b⟩
  | 2,1,b+1 => exact ⟨10,by decide,two10 b⟩
  | 2,k+2,1 => exact ⟨4*(k+2)+17,by omega,two1 k⟩
  | 2,k+2,b+2 => exact ⟨4*(k+2)+18,by omega,two2 k b⟩
  | m+3,k,b+1 => exact ⟨6*k+9,by omega,mainStep m k b⟩
theorem valid : ∀ x, Valid tm enc (enc x) (next x) := by
  rintro ⟨m,k,b⟩
  let t := min (m/3) b
  have g := sweep (m-3*t) k (b-t) t
  rw [show m-3*t+3*t = m by omega, show b-t+t = b by omega] at g
  exact Valid.add g (by intro h; cases h) (localValid (m-3*t) (k+2*t) (b-t))

theorem classification : Halts tm blank ↔ Hit next (0,0,2) :=
  start_iff (x := (0,0,2)) (c := enc) start valid (by rintro ⟨m,k,b⟩ h; cases h)

theorem exit_iff (m k b : Nat) :
    finish m k b = none ↔ m = 2 ∧ k = 0 ∧ 2 ≤ b := by
  unfold finish
  split <;> simp_all <;> omega
theorem gate_iff (m k b : Nat) :
    next (m,k,b) = none ↔ m = 2 ∧ k = 0 ∧ 2 ≤ b := by
  simp only [next,exit_iff]
  omega

end M32

namespace M447
-- Store k=(a-1)/2. All returned left lengths are odd.
abbrev State := Nat × Nat
def enc : State → Cfg | (k,b) => X (2*k+1) b
def big (k : Nat) : Nat → Option State
  | 0 => some (2*k,0)
  | 1 => some (2*k+3,0)
  | 2 => none
  | 3 => some (2*k+2,0)
  | b+4 => some (2*k+3,b)
def next : State → Option State
  | (k,b) =>
    if b = 0 then some (1,2*k+2)
    else if b ≤ 2*k then
      let t := (b-1)/2
      some (2*t+3, 2*(k-t-1)+2*((b-1)%2))
    else big k (b-(2*k+1))

theorem bigValid (k d : Nat) :
    Valid tm enc (X (2*k+1) (2*k+1+d)) (big k d) := by
  have pos : base k > 0 := by unfold base; omega
  match d with
  | 0 =>
    have g := equal k
    rw [show 4*k+1 = 2*(2*k)+1 by omega] at g
    exact ⟨base k,pos,g⟩
  | 1 =>
    have g := plus1 k
    rw [show 4*k+7 = 2*(2*k+3)+1 by omega] at g
    exact ⟨base k+7+(4*(2*k+2)+8),by omega,g⟩
  | 2 => exact ⟨_,_,gate k⟩
  | 3 =>
    have g := plus3 k
    rw [show 4*k+5 = 2*(2*k+2)+1 by omega] at g
    exact ⟨base k+10,by omega,g⟩
  | b+4 =>
    have g := plus4 k b
    rw [show 4*k+7 = 2*(2*k+3)+1 by omega,
        show 2*k+5+b = 2*k+1+(b+4) by omega] at g
    exact ⟨base k+12,by omega,g⟩

theorem valid : ∀ x, Valid tm enc (enc x) (next x) := by
  rintro ⟨k,b⟩
  simp only [next,enc]
  split
  · subst b
    exact ⟨2*k+1+13,by omega,b0 (2*k+1)⟩
  split
  · let t := (b-1)/2
    let y := k-t-1
    change Valid tm enc _ (some (2*t+3,2*y+2*((b-1)%2)))
    by_cases odd : (b-1)%2 = 0
    · have g := low1 y t
      rw [show 2*(y+1+t)+1 = 2*k+1 by omega, show 2*t+1 = b by omega,
          show 4*t+7 = 2*(2*t+3)+1 by omega] at g
      rw [odd]
      exact ⟨low y t 0,by unfold low; omega,g⟩
    · have g := low2 y t
      rw [show 2*(y+1+t)+1 = 2*k+1 by omega, show 2*t+2 = b by omega,
          show 4*t+7 = 2*(2*t+3)+1 by omega] at g
      rw [show (b-1)%2 = 1 by omega]
      exact ⟨low y t 1,by unfold low; omega,g⟩
  · have g := bigValid k (b-(2*k+1))
    rw [show 2*k+1+(b-(2*k+1)) = b by omega] at g
    exact g

theorem classification : Halts tm blank ↔ Hit next (0,0) :=
  start_iff (x := (0,0)) (c := enc) start valid (by rintro ⟨k,b⟩ h; cases h)

theorem big_iff (k d : Nat) : big k d = none ↔ d = 2 := by
  unfold big
  split <;> simp_all <;> omega
theorem gate_iff (k b : Nat) : next (k,b) = none ↔ b = 2*k+3 := by
  simp only [next]
  split
  · simp; omega
  · split <;> simp [big_iff] <;> omega
end M447

#print axioms M32.classification
#print axioms M447.classification
#print axioms M32.gate_iff
#print axioms M447.gate_iff
end Late
