import Safe144

/-!
Line 144. Binary values for ordinary suffixes and a normal form for
answers. All statements about carries below are raw-table computations.
A terminal 1 is allowed even without a preceding high bit. Thus this
grammar slightly extends Word in Safe144.
-/
namespace D144
open Out

def row (k : Nat) (w : T) := i (xs (k+1) w)
def sep (k : Nat) (w : T) := y (xs (k+1) w)
def tag := i blank
def Carry (u v : T) := Ret (b u) (a (o v))
def Batch : Nat → T → T → Prop
  | 0, u, v => Carry u v
  | k+1, u, v => ∃ t, Batch k u t ∧ Batch k t v

/-- A row 1 X^(k+1) launches exactly 2^k successive carries. -/
theorem batchRow {k u v} (h : Batch k u v) :
    Ret (row k u) (e (row k v)) := by
  induction k generalizing u v with
  | zero => exact r11 h (.more (r0 _))
  | succ k ih =>
    obtain ⟨t,h₁,h₂⟩ := h
    exact r11 (r11 (ih h₁) (.done _)) (.more (ih h₂))

theorem batchSep {k u v} (h : Batch k u v) :
    Carry (sep k u) (sep k v) :=
  byRule (r11 (batchRow h) (.done _))

inductive Digits (P : T → Nat → Prop) : T → Nat → Prop
  | nil : Digits P blank 0
  | last : Digits P tag 0
  | lo {u n} : Digits P u n → Digits P (z u) (2*n)
  | hi {u n} : Digits P u n → Digits P (y u) (2*n+1)
  | block (k : Nat) {u n} : P u n → Digits P (sep k u) (n/2^k)

def Depth : Nat → T → Nat → Prop
  | 0 => Digits (fun _ _ => False)
  | n+1 => Digits (Depth n)
def Value (u : T) (n : Nat) := ∃ d, Depth d u n
theorem vBlank : Value blank 0 := ⟨0, Digits.nil⟩
theorem vTag : Value tag 0 := ⟨0, Digits.last⟩
theorem vLo {u n} (h : Value u n) : Value (z u) (2*n) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,by cases j <;> exact Digits.lo h⟩
theorem vHi {u n} (h : Value u n) : Value (y u) (2*n+1) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,by cases j <;> exact Digits.hi h⟩
theorem vSep (k : Nat) {u n} (h : Value u n) : Value (sep k u) (n/2^k) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j+1,Digits.block k h⟩

def Plus (P : T → Nat → Prop) :=
  ∀ {u n}, P u n → ∃ v, Carry u v ∧ P v (n+1)
theorem plusBatch {P} (hp : Plus P) (k : Nat) :
    ∀ {u n}, P u n → ∃ v, Batch k u v ∧ P v (n+2^k) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    intro u n h
    obtain ⟨t,ht,ht'⟩ := ih h
    obtain ⟨v,hv,hv'⟩ := ih ht'
    have hh : n+2^(k+1)=n+2^k+2^k := by rw [Nat.pow_succ]; omega
    exact ⟨_,⟨_,ht,hv⟩,by rwa [hh]⟩

theorem plusDigits {P} (hp : Plus P) : Plus (Digits P) := by
  intro u n h
  induction h with
  | nil => exact ⟨_,bend,.hi .nil⟩
  | last => exact ⟨_,btag,.hi .last⟩
  | lo h _ => exact ⟨_,bzRule _,.hi h⟩
  | @hi u n _ ih =>
    obtain ⟨v,hv,hv'⟩ := ih
    rw [show 2*n+1+1=2*(n+1) by omega]
    exact ⟨_,byRule hv,.lo hv'⟩
  | @block k u n h =>
    obtain ⟨v,hv,hv'⟩ := plusBatch (P:=P) hp k h
    rw [← Nat.add_div_right n (show 0<(2:Nat)^k from Nat.pow_pos (by decide))]
    exact ⟨_,batchSep hv,.block k hv'⟩

theorem plusDepth (n : Nat) : Plus (Depth n) := by
  induction n with
  | zero => exact plusDigits (fun h => False.elim h)
  | succ n ih => exact plusDigits (P:=Depth n) ih
theorem plusValue : Plus Value := by
  rintro u n ⟨j,h⟩
  obtain ⟨v,hv,hv'⟩ := plusDepth j h
  exact ⟨_,hv,j,hv'⟩
theorem batchValue (k : Nat) {u n} (h : Value u n) :
    ∃ v, Batch k u v ∧ Value v (n+2^k) := plusBatch (P:=Value) plusValue k h

/-- The three answer forms preserved by P and Q. -/
inductive Clean : Out → Prop
  | carry {u n} : Value u n → Clean (a (o u))
  | right (k : Nat) {u n} : Value u n → Clean (e (row k u))
  | left (k : Nat) {u n} : Value u n → Clean (a (row k u))
inductive RowExit : Out → Prop
  | right (k : Nat) {u n} : Value u n → RowExit (e (row k u))
  | left (k : Nat) {u n} : Value u n → RowExit (a (row k u))
theorem rowClean {p} (h : RowExit p) : Clean p := by
  cases h with
  | right k h => exact .right k h
  | left k h => exact .left k h
theorem cleanQ {p} (h : Clean p) : Clean (wrap p) := by
  cases h with
  | carry h => exact .carry (vLo h)
  | right k h => exact .right (k+1) h
  | left k h => exact .carry (vSep k h)

theorem cleanP {p} (h : Clean p) : ∃ q, Apply p q ∧ RowExit q := by
  cases h with
  | carry h => exact ⟨_,.more (r0 _),.right 0 h⟩
  | right k h => exact ⟨_,.done _,.left k h⟩
  | left k h =>
    obtain ⟨t,ht,ht'⟩ := batchValue k h
    exact ⟨_,.more (batchRow ht),.right (k+1) ht'⟩

/-- The main shift starts at a word with 4h+2 leading ones, h ≥ 1. -/
def shiftWord (h : Nat) (u : T) := ones (4*h+2) u
theorem padOnes (h : Nat) (u : T) : ones (4*h) u = xs h u := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Nat.mul_succ,Nat.add_comm (4*h) 4, pad, ih]; rfl

theorem nextLeft (k : Nat) (u : T) :
    next (a (row k u)) = shiftWord (k+2) u := by
  unfold shiftWord
  rw [show 4*(k+2)+2=6+4*(k+1) by omega,pad,padOnes]
  rfl

theorem nextRight (k : Nat) (u : T) :
    next (e (row k u)) = i (i (row k u)) := rfl

/-- Either row exit takes one or two complete epochs to another shift.
The right exit includes exactly one extra batch on the ordinary suffix. -/
theorem rowRenew {w p} (h : Ret w p) (hp : RowExit p) :
    ∃ k u n m, 0 < m ∧ Value u n ∧
      run m (epoch w) = epoch (shiftWord (k+2) u) := by
  obtain ⟨t,ht,he⟩ := epoch_rule h
  cases hp with
  | @left k u n hv =>
    rw [nextLeft] at he
    exact ⟨k,_,_,_,ht,hv,he⟩
  | @right k u n hv =>
    obtain ⟨v,hv',hv''⟩ := batchValue k hv
    obtain ⟨s,hs,hs'⟩ := epoch_rule (r11 (batchRow hv') (.done _))
    rw [nextLeft] at hs'
    rw [nextRight] at he
    exact ⟨k,v,_,t+s,by omega,hv'',by rw [cat,he,hs']⟩

#print axioms plusValue
#print axioms rowRenew
end D144
