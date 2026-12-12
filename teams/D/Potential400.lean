import Safe400

/- Value400 -/

/-! The exact additive potential of line 400.
    The depth level counts each S block and one possible long end.
    Values and words are witnesses. We never need a parser or a
    uniqueness assumption about a syntactic representation. -/
namespace D400
open Out

inductive Digits (P : T → Nat → Prop) : T → Nat → Prop
  | endZ : Digits P z 1
  | low {w n} : Digits P w n → Digits P (d w) (2*n+1)
  | high {w n} : Digits P w n → Digits P (e w) (2*n)
  | block (k : Nat) {w n} : P w n → Digits P (sep k w) (n/2^k)
  | long (k : Nat) : P (full k) (2^k) → Digits P (extra k) 0

def VWord : Nat → T → Nat → Prop
  | 0 => Digits (fun _ _ => False)
  | j+1 => Digits (VWord j)

def Value (w : T) (n : Nat) := ∃ j, VWord j w n
theorem vZ : Value z 1 := ⟨0,Digits.endZ⟩
theorem vLow {w n} (h : Value w n) : Value (d w) (2*n+1) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,by cases j <;> exact Digits.low h⟩
theorem vHigh {w n} (h : Value w n) : Value (e w) (2*n) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j,by cases j <;> exact Digits.high h⟩
theorem vBlock (k : Nat) {w n} (h : Value w n) :
    Value (sep k w) (n/2^k) := by
  obtain ⟨j,h⟩ := h
  exact ⟨j+1,Digits.block k h⟩
theorem vFull (k : Nat) : Value (full k) (2^k) := by
  induction k with
  | zero => exact vZ
  | succ k ih => rw [Nat.pow_succ,Nat.mul_comm]; exact vHigh ih
theorem vLong (k : Nat) : Value (extra k) 0 := by
  obtain ⟨j,h⟩ := vFull k
  exact ⟨j+1,Digits.long k h⟩

theorem vInd {P : T → Nat → Prop}
    (endZ : P z 1)
    (low : ∀ {w n}, Value w n → P w n → P (d w) (2*n+1))
    (high : ∀ {w n}, Value w n → P w n → P (e w) (2*n))
    (block : ∀ k {w n}, Value w n → P (sep k w) (n/2^k))
    (long : ∀ k, P (extra k) 0) :
    ∀ {w n}, Value w n → P w n := by
  have aux : ∀ Q, (∀ w n, Q w n → Value w n) →
      (∀ w n, Digits Q w n → Value w n) → ∀ w n, Digits Q w n → P w n := by
    intro Q hQ hd w n h
    induction h with
    | endZ => exact endZ
    | low h ih => exact low (hd _ _ h) ih
    | high h ih => exact high (hd _ _ h) ih
    | block k h => exact block k (hQ _ _ h)
    | long k _ => exact long k
  rintro w n ⟨j,h⟩
  cases j with
  | zero => exact aux (fun _ _ => False) (fun _ _ h => h.elim) (fun _ _ h => ⟨0,h⟩) w n h
  | succ j => exact aux (VWord j) (fun _ _ h => ⟨j,h⟩) (fun _ _ h => ⟨j+1,h⟩) w n h

def PlusOne (P : T → Nat → Prop) :=
  ∀ {w n}, P w n → ∃ y, Carry w y ∧ P y (n+1)
theorem plusPower {P} (hp : PlusOne P) (k : Nat) :
    ∀ {w n}, P w n → ∃ y, Pow Carry k w y ∧ P y (n+2^k) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    intro w n h
    obtain ⟨r,hr,hr'⟩ := ih h
    obtain ⟨y,hy,hy'⟩ := ih hr'
    exact ⟨_,⟨_,hr,hy⟩,by rwa [show n+2^(k+1)=n+2^k+2^k by rw [Nat.pow_succ]; omega]⟩

theorem powerPos (k : Nat) : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
theorem plusDigits {P} (hp : PlusOne P) : PlusOne (Digits P) := by
  intro w n h
  induction h with
  | endZ => exact ⟨_,carryZ,.high .endZ⟩
  | @low w n h ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    rw [show 2*n+1+1=2*(n+1) by omega]
    exact ⟨_,carryD hy,.high hy'⟩
  | high h _ => exact ⟨_,carryE _,.low h⟩
  | @block k w n h =>
    obtain ⟨y,hy,hy'⟩ := plusPower (P:=P) hp k h
    rw [← Nat.add_div_right n (powerPos k)]
    exact ⟨_,carrySep hy,.block k hy'⟩
  | long k h =>
    have h1 := Digits.block k h
    rw [Nat.div_self (powerPos k)] at h1
    exact ⟨_,extraCarry k,h1⟩
theorem plusWord (j : Nat) : PlusOne (VWord j) := by
  induction j with
  | zero => exact plusDigits (fun h => False.elim h)
  | succ j ih => exact plusDigits (P:=VWord j) ih
theorem plusValue : PlusOne Value := by
  rintro w n ⟨j,h⟩
  obtain ⟨y,hy,hy'⟩ := plusWord j h
  exact ⟨_,hy,j,hy'⟩

/-- Pairs are aligned blocks with a strictly positive even number
of a prefixes. A long terminal counts as a pair at value zero. -/
inductive PV : T → Nat → Prop
  | block (k : Nat) {w n} : Value w n → PV (sep k w) (n/2^k)
  | long (k : Nat) : PV (extra k) 0
theorem PV.val {w n} (h : PV w n) : Value w n := by
  cases h with
  | block k h => exact vBlock k h
  | long k => exact vLong k
theorem PV.pad {w n} (h : PV w n) : PV (aa w) (n/2) := by
  cases h with
  | block k h =>
    have he := PV.block (k+1) h
    unfold sep at he
    rw [Nat.mul_succ,Nat.pow_succ,← Nat.div_div_eq_div_mul] at he
    exact he
  | long k =>
    have he := PV.long (k+1)
    unfold extra at he
    rw [Nat.mul_succ] at he
    exact he
theorem PV.ret {w x} (h : PV w x) :
    ∃ k y n, Value y n ∧ Ret w (c (sep k y)) ∧ n/2^k=x+1 := by
  cases h with
  | @block k w n h =>
    obtain ⟨y,hy,hy'⟩ := plusPower (P:=Value) plusValue k h
    exact ⟨k,y,_,hy',sepRet hy,Nat.add_div_right n (powerPos k)⟩
  | long k =>
    exact ⟨k,_,_,vFull k,extraRet k,Nat.div_self (powerPos k)⟩

theorem PV.act {w x} (h : PV w x) :
    ∃ y, Ret w (c y) ∧ PV y (x+1) := by
  obtain ⟨k,y,n,hv,hr,he⟩ := h.ret
  exact ⟨_,hr,he ▸ PV.block k hv⟩

/-- A positive-value normal suffix lies after one inserted bit.
Low and high digits may occur before the bit. -/
inductive Mark : T → Nat → Prop
  | one {w n} : Value w n → 0 < n → Mark (i w) (2*n)
  | zero {w n} : Value w n → 0 < n → Mark (o w) (2*n+1)
  | low {w n} : Mark w n → Mark (d w) (2*n+1)
  | high {w n} : Mark w n → Mark (e w) (2*n)

theorem Mark.ge {w n} (h : Mark w n) : 2 ≤ n := by
  induction h <;> omega
theorem markZeroA {w n} (h : Value (a w) n) :
    ∃ y, Carry (o (a w)) y ∧ Mark y (2*n+1+1) := by
  obtain ⟨y,hy,hy'⟩ := plusValue h
  rw [show 2*n+1+1=2*(n+1) by omega]
  exact ⟨_,shiftA hy,.one hy' (by omega)⟩
theorem markZero {w n} (h : Value w n) (hn : 0 < n) :
    ∃ y, Carry (o w) y ∧ Mark y (2*n+1+1) := by
  refine vInd (P:=fun w n => 0<n → ∃ y, Carry (o w) y ∧ Mark y (2*n+1+1))
    (fun _ => markZeroA vZ) (fun h _ _ => markZeroA (vLow h)) ?_
    (fun k {_ _} h _ => markZeroA (vBlock k h)) (fun _ h => by omega) h hn
  intro w n h _ hn
  rw [show 2*(2*n)+1+1=2*(2*n+1) by omega]
  exact ⟨_,carryD (carry1 w),.high (.zero h (by omega))⟩
theorem plusMark : PlusOne Mark := by
  intro w n h
  induction h with
  | one h hn => exact ⟨_,carry1 _,.zero h hn⟩
  | zero h hn => exact markZero h hn
  | @low w n h ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    rw [show 2*n+1+1=2*(n+1) by omega]
    exact ⟨_,carryD hy,.high hy'⟩
  | high h _ => exact ⟨_,carryE _,.low h⟩

#print axioms plusValue
#print axioms plusMark
end D400

/- Measure400 -/

/-! The size estimate for the unique realignment after a one-bit shift.
    q is an exponent. r = 2^q is the leading power in j+1. -/
namespace D400
open Out

theorem valueNormal {w n} (h : Value w n) : Normal w := by
  have hh : ∀ P, (∀ w n, P w n → Normal w) → ∀ w n, Digits P w n → Normal w := by
    intro P hP w n h
    induction h with
    | endZ => exact nz
    | low _ ih => exact nd ih
    | high _ ih => exact ne ih
    | block k h => exact ns k (hP _ _ h)
    | long k _ => exact nextra k
  obtain ⟨j,h⟩ := h
  induction j generalizing w n with
  | zero => exact hh (fun _ _ => False) (fun _ _ h => h.elim) w n h
  | succ j ih => exact hh (VWord j) (fun _ _ h => ih h) w n h

theorem PV.toPair {w n} (h : PV w n) : Pair w := by
  cases h with
  | block k h => exact .block k (valueNormal h)
  | long k => exact .long k

def Scale (f j p : Nat) :=
  ∃ q c : Nat,
    2^q ≤ j+1 ∧ j+1 < 2*2^q ∧ f+j+1 = 2^q*c ∧
    3*2^q < 2*f ∧ (1 < 2^q → 3*2^q+2 ≤ 2*f) ∧
    4*(2^q*(2^q*p)) ≤ f+j+1+3*2^q ∧ (j=0 → f ≤ 4*p+3)

def Measured (w : T) (f : Nat) :=
  ∃ j y p, Contact w j y ∧ PV y p ∧ Scale f j p

theorem scaleZero (f p : Nat) (hf : 2 ≤ f) (hp : 4*p ≤ f+4) (hq : f ≤ 4*p+3) :
    Scale f 0 p := by
  refine ⟨0,f+1,by decide,by decide,by simp,?_,?_,?_,fun _ => hq⟩
  · change 3 < 2*f
    omega
  · intro h
    exact False.elim ((by decide : ¬ 1 < (2:Nat)^0) h)
  · simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero]
    omega

theorem scaleHalf (r p : Nat) :
    2*r*(2*r*(p/2)) ≤ 2*(r*(r*p)) := by
  have ha : 2*r*(p/2) ≤ r*p := by
    rw [Nat.mul_comm 2 r, Nat.mul_assoc]
    exact Nat.mul_le_mul_left r (by omega)
  rw [← Nat.mul_assoc 2 r (r*p)]
  exact Nat.mul_le_mul_left _ ha

theorem scaleUp {f j p F J} (h : Scale f j p)
    (hd : (F=2*f ∧ J=2*j+1) ∨ (3 ≤ f ∧ F+1=2*f ∧ J=2*j+2)) :
    Scale F J (p/2) := by
  obtain ⟨q,c,h1,h2,h3,h4,h5,h6,_⟩ := h
  refine ⟨q+1,c,?_⟩
  rw [Nat.pow_succ, Nat.mul_comm (2^q) 2, Nat.mul_assoc 2 (2^q) c]
  have hh := scaleHalf (2^q) p
  have hp := powerPos q
  omega

theorem highMeasured {w f} (h : Measured w f) : Measured (e w) (2*f) := by
  obtain ⟨j,y,p,hc,hv,hs⟩ := h
  exact ⟨_,_,_,contactHigh hc,hv.pad,scaleUp hs (Or.inl ⟨rfl,rfl⟩)⟩
theorem lowMeasured {w y f} (hf : 2 ≤ f) (hg : Carry w y)
    (h : Measured y (f+1)) : Measured (d w) (2*f+1) := by
  obtain ⟨j,v,p,hc,hv,hs⟩ := h
  exact ⟨_,_,_,contactLow hg hc,hv.pad,scaleUp hs (Or.inr ⟨by omega,by omega,rfl⟩)⟩

theorem measureA {w n} (hn : 0 < n) (hp : PV (aa (a w)) (n/2)) :
    Measured (i (a w)) (2*n) ∧ Measured (o (a w)) (2*n+1) := by
  obtain ⟨y,hr,hy⟩ := hp.act
  have h0 : Ret (a (o (o (a w)))) (c (aa (a w))) :=
    ra (r000 (i w)) (.vx (r1 (i w)))
  exact ⟨⟨_,_,_,.stop hr hy.toPair,hy,scaleZero _ _ (by omega) (by omega) (by omega)⟩,
         ⟨_,_,_,.stop h0 hp.toPair,hp,scaleZero _ _ (by omega) (by omega) (by omega)⟩⟩

theorem measuredBits {w n} (h : Value w n) (hn : 0<n) :
    Measured (i w) (2*n) ∧ Measured (o w) (2*n+1) := by
  refine vInd (P:=fun w n => 0<n → Measured (i w) (2*n) ∧ Measured (o w) (2*n+1))
    ?_ ?_ ?_ ?_ ?_ h hn
  · intro hn
    exact measureA hn (.long 0)
  · intro w n h _ hn
    have hp : PV (aa (d w)) ((2*n+1)/2) := by
      rw [show (2*n+1)/2=n by omega]
      simpa only [Nat.pow_zero,Nat.div_one] using PV.block 0 h
    exact measureA hn hp
  · intro w n h ih hn
    have hh := ih (by omega)
    exact ⟨highMeasured hh.1,lowMeasured (f:=2*n) (by omega) (carry1 _) hh.2⟩
  · intro k w n h hn
    exact measureA hn (PV.block k h).pad
  · intro _ hn
    omega

def Both (w : T) (f : Nat) :=
  Measured w f ∧ ∃ y, Carry w y ∧ Measured y (f+1)
theorem bothZeroA {w n} (h : Value (a w) n) (hn : 0<n) :
    Both (o (a w)) (2*n+1) := by
  obtain ⟨y,hy,hy'⟩ := plusValue h
  refine ⟨(measuredBits h hn).2,_,shiftA hy,?_⟩
  rw [show 2*n+1+1=2*(n+1) by omega]
  exact (measuredBits hy' (by omega)).1
theorem bothZero {w n} (h : Value w n) (hn : 0<n) : Both (o w) (2*n+1) := by
  refine vInd (P:=fun w n => 0<n → Both (o w) (2*n+1))
    (fun h => bothZeroA vZ h) (fun h _ hn => bothZeroA (vLow h) hn) ?_
    (fun k {_ _} h hn => bothZeroA (vBlock k h) hn) (fun _ h => by omega) h hn
  intro w n h _ hn
  refine ⟨(measuredBits (vHigh h) hn).2,_,carryD (carry1 w),?_⟩
  rw [show 2*(2*n)+1+1=2*(2*n+1) by omega]
  exact highMeasured (measuredBits h (by omega)).2

theorem measuredBoth {w f} (h : Mark w f) : Both w f := by
  induction h with
  | zero h hn => exact bothZero h hn
  | one h hn =>
    have hh := measuredBits h hn
    exact ⟨hh.1,_,carry1 _,hh.2⟩
  | @low w n h ih =>
    obtain ⟨_,y,hg,hm⟩ := ih
    refine ⟨lowMeasured h.ge hg hm,_,carryD hg,?_⟩
    rw [show 2*n+1+1=2*(n+1) by omega]
    exact highMeasured hm
  | high h ih =>
    obtain ⟨hh,y,hg,hm⟩ := ih
    exact ⟨highMeasured hh,_,carryE _,lowMeasured h.ge hg hm⟩

theorem measure {w f} (h : Mark w f) : Measured w f := (measuredBoth h).1
#print axioms measure
end D400

/- Clear400 -/
namespace D400
open Out

/-- The numerical invariant. At zero we also have a short initial
run of high digits. Including the value in the witness makes the
exceptional transfer exact. -/
def Short (w : T) := ∃ p, PV p 0 ∧ (w=p ∨ w=e p ∨ w=e (e p))
def Inv (q : Out) :=
  ∃ k w n, q=c (sep k w) ∧ Value w n ∧
    2^k ≤ n+1 ∧ n < 3*2^k ∧ (n=0 → Short w)

def Limits (m f : Nat) :=
  8 ≤ 2^firstPower m ∧ 8 ≤ f ∧ 8*f < 11*2^firstPower m ∧
  (2*f ≤ 2^firstPower m ∨ (m%2=0 ∧ 9*2^firstPower m ≤ 8*(f+1)))
def ReachedMark (q : Out) :=
  ∃ m w f, Walk q (c (rep m (d w))) ∧ Mark w f ∧ Limits m f

theorem settled {k x w r} (hs : Shift w (t r)) (hr : Mark r (x+1)) :
    ∃ y, Pow Shift k w (t y) ∧ Mark y (x+2^k) := by
  induction k with
  | zero => exact ⟨_,hs,hr⟩
  | succ k ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨y,hy,hy'⟩ := plusPower (P:=Mark) plusMark k hu'
    refine ⟨_,⟨_,hu,liftPow (F:=t) (fun h => shiftT h) hy⟩,?_⟩
    rwa [show x+2^(k+1)=x+2^k+2^k by rw [Nat.pow_succ]; omega]

theorem scanFirst (k : Nat) {m f n} (hb : Limits m f) (he : n / 2^k=f) :
    0 < n ∧ Limits (m+2*k+5) (n+2^(k+1)) := by
  obtain ⟨h1,h2,h3,_⟩ := hb
  have h4 := Nat.div_le_self n (2^k)
  have h0 : n < (f+1)*2^k :=
    (Nat.div_lt_iff_lt_mul (powerPos k)).mp (by omega)
  have hu := Nat.mul_le_mul_right (2^k) (show f+3 ≤ 2*2^firstPower m by omega)
  rw [Nat.add_mul,Nat.one_mul] at h0
  rw [Nat.add_mul,Nat.mul_assoc] at hu
  have hB : 4*(2^firstPower m*2^k) ≤ 2^firstPower (m+2*k+5) := by
    have hl : firstPower m + k + 2 ≤ firstPower (m+2*k+5) := by
      unfold firstPower
      omega
    have hh := Nat.pow_le_pow_right (show 0<2 by decide) hl
    rw [Nat.pow_add,Nat.pow_add,show (2:Nat)^2=4 by decide,Nat.mul_comm _ 4] at hh
    exact hh
  have hm : 2*(n+2^(k+1)) ≤ 2^firstPower (m+2*k+5) := by
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2]
    omega
  exact ⟨by omega,by omega,by omega,by omega,Or.inl hm⟩

theorem repeatedBlock {P} (hg : PlusOne P) (k : Nat) {w n} (h : P w n) (r : Nat) :
    ∃ y, Pow Shift r (sep k w) (sep k y) ∧ P y (n+2^(k+r)) := by
  induction r with
  | zero =>
    obtain ⟨y,hy,hy'⟩ := plusPower (P:=P) hg k h
    exact ⟨_,shiftA (carrySep hy),hy'⟩
  | succ r ih =>
    obtain ⟨u,hu,hu'⟩ := ih
    obtain ⟨y,hy,hy'⟩ := plusPower (P:=P) hg (k+r) hu'
    have liftBlock : ∀ {w y}, Pow Carry (k+r) w y →
        Pow Shift r (sep k w) (sep k y) := by
      clear hu hu' hy hy'
      induction r with
      | zero => exact fun h => shiftA (carrySep h)
      | succ r ih =>
        rintro u y ⟨z,hz,hy⟩
        exact ⟨_,ih hz,ih hy⟩
    refine ⟨_,⟨_,hu,liftBlock hy⟩,?_⟩
    rwa [show n+2^(k+(r+1))=n+2^(k+r)+2^(k+r) by rw [← Nat.add_assoc,Nat.pow_succ]; omega]

theorem liftedBlock {P} (hg : PlusOne P) (k : Nat) {w u x n}
    (hs : Shift w (sep k u)) (hu : P u n) (hx : n/2^k=x+1) (r : Nat) :
    ∃ y t, Pow Shift r w (sep k y) ∧ P y t ∧ t/2^k=x+2^r := by
  induction r with
  | zero => exact ⟨_,_,hs,hu,hx⟩
  | succ r ih =>
    obtain ⟨v,t,hv,hv',he⟩ := ih
    obtain ⟨y,hy,hy'⟩ := repeatedBlock (P:=P) hg k hv' r
    refine ⟨_,_,⟨_,hv,hy⟩,hy',?_⟩
    rw [Nat.pow_add,Nat.mul_comm (2^k) _,Nat.add_mul_div_right _ _ (powerPos k),he,
        Nat.pow_succ]
    omega

def ScanAt (w : T) (x : Nat) :=
  ∀ (q : Out) (m r : Nat), Limits m (x+2^r) →
    (∀ y, Pow Shift r w y → Walk q (c (rep m (o y)))) → ReachedMark q

def ScanPos (P : T → Nat → Prop) :=
  ∀ w x, P w x → 0 < x → ScanAt w x
theorem scanBit {w u x} (hs : Shift w (t u)) (hu : Mark u (x+1)) : ScanAt w x := by
  intro q m r hh hw
  obtain ⟨y,hy,hy'⟩ := settled (k:=r) hs hu
  exact ⟨_,_,_,hw _ hy,hy',hh⟩

theorem scanBlock {P} (hg : PlusOne P) (hc : ScanPos P) (k : Nat) {w u x n}
    (hs : Shift w (sep k u)) (hu : P u n) (hx : n/2^k=x+1) : ScanAt w x := by
  intro q m r hh hw
  obtain ⟨y,t,hy,hy',he⟩ := liftedBlock (P:=P) hg k hs hu hx r
  obtain ⟨ht,hb⟩ := scanFirst k hh he
  exact hc y t hy' ht q _ _ hb (fun _ h => (hw _ hy).trans (blockWalk m h))

theorem scanDigits {P} (hg : PlusOne P) (hc : ScanPos P)
    (hv : ∀ w x, Digits P w x → Value w x) : ScanPos (Digits P) := by
  intro w n h hn
  cases h with
  | endZ => exact scanBit (shiftA carryZ) (.one vZ (by decide))
  | low h =>
    obtain ⟨y,hy,hy'⟩ := plusValue (hv _ _ h)
    have hh := Mark.one hy' (by omega)
    apply scanBit (shiftA (carryD hy))
    rw [show ∀ n : Nat, 2*n+1+1=2*(n+1) from fun n => by omega]
    exact hh
  | high h => exact scanBit (shiftT (carry1 _)) (.zero (hv _ _ h) (by omega))
  | @block k w n h =>
    obtain ⟨y,hy,hy'⟩ := plusPower (P:=P) hg k h
    exact scanBlock (P:=P) hg hc k (shiftA (carrySep hy)) hy' (Nat.add_div_right _ (powerPos k))
  | long _ _ => omega

theorem scanWord (j : Nat) : ScanPos (VWord j) := by
  induction j with
  | zero =>
    exact scanDigits (P:=fun _ _ => False) (fun h => False.elim h)
      (fun _ _ h => False.elim h) (fun _ _ h => ⟨0,h⟩)
  | succ j ih =>
    exact scanDigits (P:=VWord j) (plusWord j) ih (fun _ _ h => ⟨j+1,h⟩)
theorem scanValue : ScanPos Value := by
  rintro w x ⟨j,h⟩
  exact scanWord j w x h

theorem scanPair {w n} (h : PV w n) : ScanAt w n := by
  cases h with
  | @block k w n h =>
    obtain ⟨y,hy,hy'⟩ := plusPower (P:=Value) plusValue k h
    exact scanBlock (P:=Value) plusValue scanValue k (shiftA (carrySep hy)) hy'
      (Nat.add_div_right _ (powerPos k))
  | long k =>
    exact scanBlock (P:=Value) plusValue scanValue k (shiftA (extraCarry k))
      (vFull k) (Nat.div_self (powerPos k))

theorem PV.toShift {w x y} (h : PV w x) (hg : Carry w y) : Shift w y := by
  cases h <;> exact shiftA hg

theorem zeroInput {w} (h : Short w) (q : Out) (hb : Limits 6 8)
    (hw : ∀ y, Pow Shift 3 w y → Walk q (c (rep 6 (o y)))) : ReachedMark q := by
  obtain ⟨p,hp,hs⟩ := h
  obtain ⟨k,y,n,hy,hr,hn⟩ := hp.ret
  have hv : Value (sep k y) 1 := by
    change n/2^k=1 at hn
    rw [← hn]
    exact vBlock _ hy
  have hg : Carry (o p) (i (sep k y)) := by
    have hh : Carry p (sep k y) := ra hr (.cv _)
    exact hp.toShift hh
  have hm : Mark (i (sep k y)) 2 := .one hv (by decide)
  rcases hs with rfl|rfl|rfl
  · exact scanPair hp q 6 3 hb hw
  · have h2 : Pow Shift 1 (e p) (t (i (sep k y))) :=
      ⟨_,shiftT (carry1 _),shiftT hg⟩
    obtain ⟨u,hu,hu'⟩ := plusPower (P:=Mark) plusMark 1 hm
    obtain ⟨v,hv,hv'⟩ := plusPower (P:=Mark) plusMark 2 hu'
    have h4 : Pow Shift 2 (e p) (t u) :=
      ⟨_,h2,liftPow (F:=t) (fun h => shiftT h) hu⟩
    have h8 : Pow Shift 3 (e p) (t v) :=
      ⟨_,h4,liftPow (F:=t) (fun h => shiftT h) hv⟩
    exact ⟨_,_,_,hw _ h8,hv',hb⟩
  · have h4 : Pow Shift 2 (e (e p)) (t (e (i (sep k y)))) :=
      ⟨_,⟨_,shiftT (carry1 _),shiftT (carryD (carry1 p))⟩,
         ⟨_,shiftT (carryE _),shiftT (carryD hg)⟩⟩
    obtain ⟨v,hv,hv'⟩ := plusPower (P:=Mark) plusMark 2 (Mark.high hm)
    have h8 : Pow Shift 3 (e (e p)) (t v) :=
      ⟨_,h4,liftPow (F:=t) (fun h => shiftT h) hv⟩
    exact ⟨_,_,_,hw _ h8,hv',hb⟩

theorem clearInvariant {q} (h : Inv q) : ReachedMark q := by
  obtain ⟨k,w,x,rfl,hv,h1,h2,h3⟩ := h
  have hs : ∀ y, Pow Shift (k+3) w y →
      Walk (c (sep k w)) (c (rep (2*k+6) (o y))) := by
    intro y hy
    have hw := evenWalk (k:=k+1) hy
    rw [Nat.mul_succ] at hw
    exact hw
  have hl : Limits (2*k+6) (x+2^(k+3)) := by
    unfold Limits
    rw [show firstPower (2*k+6)=k+3 by unfold firstPower; omega,Nat.pow_add]
    have hp := powerPos k
    rw [show (2:Nat)^3=8 by decide]
    omega
  by_cases hx : x=0
  · have hk : k=0 := by
      cases k with
      | zero => rfl
      | succ k =>
        rw [Nat.pow_succ] at h1
        have hh := powerPos k
        omega
    subst k
    subst x
    exact zeroInput (h3 rfl) _ hl hs
  · exact scanValue w x hv (by omega) _ _ _ hl hs

#print axioms clearInvariant
end D400

/- Guard400 -/
namespace D400

/-- A sufficient collision budget. The reserve depends on the number
of binary digits processed before the highest one of j. -/
def Reserve (m j p : Nat) :=
  8*j ≤ 7*2^firstPower m ∧ j < 2^firstPower m ∧
  (j=0 → 0<p ∧ p ≤ 2^firstPower m) ∧
  ∀ l : Nat, 2^l ≤ j →
    2^l*(2^l*p) ≤ 2^firstPower m ∧
    (m%2=1 → 2*(2^l*(2^l*p)) ≤ 2^firstPower m)

theorem leadingBound {m f q c j : Nat} (hl : Limits m f)
    (h1 : j+1 < 2*2^q) (h2 : 3*2^q < 2*f) (h3 : f+j+1 = 2^q*c) :
    8*j ≤ 7*2^firstPower m ∧ j < 2^firstPower m := by
  obtain ⟨hb,hf,hu,hv⟩ := hl
  have ht : q < firstPower m := by
    apply Nat.lt_of_not_ge
    intro h
    have he := Nat.pow_le_pow_right (show 0<2 by decide) h
    omega
  by_cases he : q+1=firstPower m
  · have hd : 2^firstPower m=2^q*2 := by rw [← he,Nat.pow_succ]
    have ha : c ≤ 4 := by
      apply Nat.le_of_not_gt
      intro h
      have h5 := Nat.mul_le_mul_left (2^q) (show 5 ≤ c by omega)
      omega
    have h4 := Nat.mul_le_mul_left (2^q) ha
    omega
  · have h4 := Nat.pow_le_pow_right (show 0<2 by decide)
      (show q+2 ≤ firstPower m by omega)
    rw [Nat.pow_succ,Nat.pow_succ] at h4
    omega

theorem sizeBound {f j r p : Nat} (hr : 2 ≤ r)
    (hj : j+1 < 2*r) (hp : 4*(r*(r*p)) ≤ f+j+1+3*r) :
    3*(r*(r*p)) ≤ 2*f := by
  by_cases he : p=0
  · simp [he]
  · have ht := Nat.mul_le_mul_left r (show 1 ≤ p by omega)
    rw [Nat.mul_one] at ht
    have hh := Nat.mul_le_mul_left r (show 2 ≤ r*p by omega)
    omega

theorem reserve {m f j p} (hl : Limits m f) (hs : Scale f j p) : Reserve m j p := by
  obtain ⟨q,c,h1,h2,h3,h4,_,h6,h7⟩ := hs
  obtain ⟨hj,hj'⟩ := leadingBound hl h2 h4 h3
  obtain ⟨hb,hf,hu,hv⟩ := hl
  refine ⟨hj,hj',?_,?_⟩
  · intro he
    have hr := powerPos q
    rw [show (2:Nat)^q=1 by omega,Nat.one_mul,Nat.one_mul] at h6
    omega
  · intro l h
    have ht := powerPos l
    have hq : l ≤ q := by
      apply Nat.le_of_not_gt
      intro hlt
      have hh := Nat.pow_le_pow_right (show 0<2 by decide) (show q+1≤l by omega)
      rw [Nat.pow_succ] at hh
      omega
    have hh := sizeBound (r:=2^q) (by omega) h2 h6
    have hp := Nat.pow_le_pow_right (show 0<2 by decide) hq
    have hr := Nat.mul_le_mul hp (Nat.mul_le_mul_right p hp)
    omega
#print axioms reserve
end D400

/- Repeat400 -/
namespace D400
open Out

/-- The intermediate aligned words reached while reading the
binary expansion of the contact index. -/
inductive Aligned : T → Nat → Prop
  | pair {w n} : PV w n → Aligned w n
  | high {w n} : Value w n → Aligned (e w) (2*n)
theorem Aligned.val {w n} (h : Aligned w n) : Value w n := by
  cases h with
  | pair h => exact h.val
  | high h => exact vHigh h

theorem vFirst {w n} (h : Value w n) : PV (sep 0 w) n := by
  simpa only [Nat.pow_zero,Nat.div_one] using PV.block 0 h

theorem Aligned.read {w n} (h : Aligned w n) :
    ∃ y a, Ret w (c y) ∧ PV (aa y) a ∧ a ≤ 2*n := by
  cases h with
  | pair h =>
    obtain ⟨y,hy,hp⟩ := h.act
    exact ⟨_,_,hy,hp.pad,by omega⟩
  | high h => exact ⟨_,_,r1 _,vFirst h,by omega⟩

def Tag (k j : Nat) (w : T) (x : Nat) :=
  Aligned w x ∧ (j=0 → PV w x) ∧
  (2*j ≤ 2^k → x=0 → ∃ p, PV p 0 ∧ (w=p ∨ w=e p)) ∧
  (4*j ≤ 3*2^k → x=0 → Short w)

theorem pairTag (k j : Nat) {w x} (hp : PV w x) : Tag k j w x := by
  refine ⟨.pair hp,fun _ => hp,?_,?_⟩
  · intro _ he
    subst x
    exact ⟨_,hp,Or.inl rfl⟩
  · intro _ he
    subst x
    exact ⟨_,hp,Or.inl rfl⟩

theorem highTag {k j w x} (h : Tag k j w x) :
    Tag (k+1) (2^k+j) (e w) (2*x) := by
  obtain ⟨ha,hb,hc,_⟩ := h
  have hk := powerPos k
  refine ⟨.high ha.val,fun h => False.elim (by omega),?_,?_⟩
  · rw [Nat.pow_succ]
    intro hj hx
    have hh := hb (by omega)
    rw [show x=0 by omega] at hh
    exact ⟨_,hh,Or.inr rfl⟩
  · rw [Nat.pow_succ]
    intro hj hx
    obtain ⟨p,hp,hw⟩ := hc (by omega) (by omega)
    rcases hw with rfl|rfl
    · exact ⟨_,hp,Or.inr (Or.inl rfl)⟩
    · exact ⟨_,hp,Or.inr (Or.inr rfl)⟩

theorem foldSize {k j v w p} (h : Fold k j v w) (hp : PV v p) :
    ∃ x, Tag k j w x ∧ x ≤ 2^k*p := by
  induction h with
  | base => exact ⟨_,pairTag _ _ hp,by simp⟩
  | @low k j v r y _ hy ih =>
    obtain ⟨x,ht,hx⟩ := ih hp
    obtain ⟨u,a,hu,ha,hs⟩ := ht.1.read
    cases Out.c.inj (unique hy hu)
    refine ⟨_,pairTag _ _ ha,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    omega
  | @high k j v r _ ih =>
    obtain ⟨x,ht,hx⟩ := ih hp
    refine ⟨_,highTag ht,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
    omega

/-- If j is zero, d is the incoming separator index. Otherwise
l is the number of bits strictly below the highest one, and t
counts all the zero bits above it. -/
def Budget (k j p t n : Nat) :=
  (j=0 ∧ ∃ d, t=d+k+1 ∧ 2^t ≤ n ∧ n < 2^t + 2^d*p) ∨
  (∃ l u, t+l+1=k ∧ 2^l ≤ j ∧ u ≤ 2^l*p ∧ n+1=u+2^t)

theorem budgetStep {k j p t n} (h : Budget k j p t n) :
    Budget (k+1) j p (t+1) (n+2^t) := by
  rcases h with ⟨hj,d,hd,hl,hu⟩|⟨l,u,ht,hj,hu,hn⟩
  · exact Or.inl ⟨hj,d,by omega,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩
  · exact Or.inr ⟨l,u,by omega,hj,hu,by rw [Nat.pow_succ]; omega⟩

theorem nextPair (t : Nat) (w : T) : aa (sep t w) = sep (t+1) w := by
  unfold sep
  rw [Nat.mul_succ]
  rfl

theorem foldExit {k j v w p} (h : Fold k j v w) (hp : PV v p) (hz : j=0 → 0<p) :
    ∃ y t r n, Ret w (c y) ∧ aa y=sep t r ∧ Value r n ∧ Budget k j p t n ∧
      (8*j ≤ 7*2^k → n=0 → Short r) := by
  induction h with
  | base =>
    have hpos := hz rfl
    cases hp with
    | long _ => omega
    | @block d w n hv =>
      obtain ⟨r,hr,hr'⟩ := plusPower (P:=Value) plusValue d hv
      have hl : 2^d ≤ n := by
        have hd := (Nat.le_div_iff_mul_le (powerPos d)).mp hpos
        simpa using hd
      have hu := (Nat.div_lt_iff_lt_mul (powerPos d)).mp
        (show n/2^d < n/2^d+1 by omega)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/2^d)] at hu
      refine ⟨_,d+1,r,_,sepRet hr,nextPair _ _,hr',?_,?_⟩
      · exact Or.inl ⟨rfl,d,rfl,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩
      · intro _ h
        have := powerPos d
        omega
  | @low k j v r y hf hy ih =>
    obtain ⟨z,t,u,n,hz',he,hv,hb,_⟩ := ih hp hz
    cases Out.c.inj (unique hy hz')
    obtain ⟨x,hx,hx'⟩ := plusPower (P:=Value) plusValue t hv
    refine ⟨_,t+1,x,_,?_,nextPair _ _,hx',budgetStep hb,?_⟩
    · rw [he]
      exact sepRet hx
    · intro _ h
      have := powerPos t
      omega
  | @high k j v r hf _ =>
    obtain ⟨u,ht,hu⟩ := foldSize hf hp
    refine ⟨d r,0,r,u,r1 _,rfl,ht.1.val,?_,?_⟩
    · exact Or.inr ⟨k,u,by omega,by omega,hu,by simp⟩
    · intro hj he
      rw [Nat.pow_succ] at hj
      exact ht.2.2.2 (by omega) he

/-- The final ordinary word satisfies the same invariant. The
odd-length input performs an extra 2^t carries on that word. -/
theorem budgetBounds {m j p t n} (hr : Reserve m j p)
    (hb : Budget (firstPower m) j p t n) :
    2^t ≤ n+1 ∧ n < 3*2^t ∧ (m%2=1 → n+2^t < 3*2^t) := by
  obtain ⟨_,_,hz,hs⟩ := hr
  rcases hb with ⟨hj,d,hd,hl,hu⟩|⟨l,u,ht,hj,hu,hn⟩
  · have he := Nat.mul_le_mul_left (2^d) (hz hj).2
    have hp : 2^t=2^d*2^firstPower m*2 := by rw [hd,Nat.pow_succ,Nat.pow_add]
    omega
  · obtain ⟨h1,h2⟩ := hs l hj
    have he := Nat.mul_le_mul_left (2^l) hu
    have hp : 2^firstPower m=2^l*2^t*2 := by rw [← ht,Nat.pow_succ,Nat.pow_add,Nat.mul_comm (2^t)]
    have ha : u ≤ 2^t*2 := by
      apply Nat.le_of_mul_le_mul_left _ (powerPos l)
      rw [← Nat.mul_assoc]
      omega
    have ha' : m%2=1 → u≤2^t := by
      intro hm
      have := h2 hm
      apply Nat.le_of_mul_le_mul_left _ (powerPos l)
      omega
    omega

theorem renewInvariant {m w f} (h : Mark w f) (hl : Limits m f) :
    ∃ q, Walk (c (rep m (d w))) q ∧ Inv q := by
  obtain ⟨j,y,p,ht,hp,hs⟩ := measure h
  have hr := reserve hl hs
  obtain ⟨r,hfold,_,hf⟩ := (splitAtPower (firstPower m) ht).1 hr.2.1
  obtain ⟨u,t,v,n,hu,he,hv,hb,hshort⟩ := foldExit hfold hp (fun e => (hr.2.2.1 e).1)
  obtain ⟨hlow,hup,hodd⟩ := budgetBounds hr hb
  have startC := edgeC m w
  by_cases hm : m%2=0
  · rw [show 2*firstPower m+2=m+2 by unfold firstPower; omega] at hf
    have hw : Walk (c (rep m (d w))) (c (aa u)) :=
      startC.trans (edgeA (ra hf (.vx hu)))
    exact ⟨_,hw,t,v,n,congrArg c he,hv,hlow,hup,hshort hr.1⟩
  · rw [show 2*firstPower m+2=m+3 by unfold firstPower; omega] at hf
    obtain ⟨x,hx,hx'⟩ := plusPower (P:=Value) plusValue t hv
    have hw : Ret (aa u) (c (sep t x)) := by rw [he]; exact sepRet hx
    have hw' := ((startC.trans (edgeA hf)).trans (edgeD hu)).trans (edgeA hw)
    have ht := powerPos t
    exact ⟨_,hw',t,x,_,rfl,hx',by omega,hodd (by omega),fun h => False.elim (by omega)⟩

theorem recurrence {q} (h : Inv q) : ∃ r, Walk q r ∧ Inv r := by
  obtain ⟨m,w,f,hw,hm,hl⟩ := clearInvariant h
  obtain ⟨r,hr,hr'⟩ := renewInvariant hm hl
  exact ⟨r,hw.trans hr,hr'⟩

theorem seedInvariant : Inv seed := by
  have h : Value (sep 1 (lows 4)) 15 :=
    vBlock 1 (vLow (vLow (vLow (vLow vZ))))
  exact ⟨3,_,_,rfl,h,by decide,by decide,fun h => False.elim (by omega)⟩

theorem forever (k : Nat) :
    ∃ n q, k ≤ n ∧ run n init = edge q ∧ Inv q := by
  induction k with
  | zero =>
    obtain ⟨n,_,h,_⟩ := blankSeed
    exact ⟨n,seed,Nat.zero_le _,h,seedInvariant⟩
  | succ k ih =>
    obtain ⟨n,q,hn,he,hq⟩ := ih
    obtain ⟨r,⟨j,hj,ht⟩,hr⟩ := recurrence hq
    exact ⟨n+j,r,by omega,by rw [cat,he,ht],hr⟩

/-- Line 400, 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA,
never enters the halting state from a blank two-sided tape. -/
theorem nonhalting (k : Nat) : ¬halted (run k (Cfg.R State.A blank blank)) := by
  obtain ⟨n,q,hn,he,_⟩ := forever k
  have hs : ¬ halted (run n init) := by
    rw [he]
    cases q <;> simp [edge,finish,halted]
  exact safe_to hs k hn

#print axioms foldExit
#print axioms budgetBounds
#print axioms recurrence
#print axioms nonhalting
end D400
