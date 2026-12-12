import Stack144

/-!
Line 144. Soundness of a sweep moving a displaced bit over a stream
of ordinary blocks. The end of the stream may carry a terminal tag.
This is a conditional renewal theorem. No hypothesis about indefinitely
many sweeps is inferred from a simulated prefix.
-/
namespace D144
open Out

def bit (d : Bool) (w : T) := o (o (o (push d w)))
def probeBit (d : Bool) (w : T) := b (push d w)
def front (n : Nat) (K : Stack) := pushP (2*n) K

/-- A single digit without simultaneous ones. -/
theorem digitLow (d : Bool) (w : T) :
    Ret (probeBit d (z w)) (a (o (y (push d w)))) := by
  cases d
  · exact bzRule _
  · exact r11 (r11 (r0 (o (o (o w)))) (.done _)) (.more (r100e (r0 w)))

theorem digitHigh (w : T) :
    Ret (probeBit false (y w)) (a (o (y (i w)))) := bzRule _

theorem digitOver (d : Bool) (w : T) :
    Ret (probeBit true (y (bit d w))) (e (x (x (probeBit d w)))) :=
  r11 (r11 (r0 (o (o (i (bit d w))))) (.done _)) (.more (r100a (r100e (r0 _))))

/-- At a separator, a displaced 1 also adds a batch of ordinary carries
to its far side. A displaced 0 leaves that suffix unchanged. -/
inductive Across : Bool → Nat → T → T → Prop
  | keep (k : Nat) (w : T) : Across false k w w
  | add {k w v} : Batch k w v → Across true k w v

theorem sepShift {d k w u} (h : Across d k w u) :
    Ret (probeBit d (sep k w)) (a (o (sep k (i u)))) := by
  unfold sep
  rw [xs_i]
  cases h with
  | keep k w => exact bzRule _
  | @add k w v hv =>
    exact r11 (r11 (r0 (o (o (row k w)))) (.done _)) (.more (r100e (batchRow hv)))

theorem acrossValue (d : Bool) (k : Nat) {w n} (h : Value w n) :
    ∃ v, Across d k w v ∧ Value v (n + if d then 2^k else 0) := by
  cases d with
  | false => exact ⟨_,.keep k _,h⟩
  | true =>
    obtain ⟨v,hv,hv'⟩ := batchValue k h
    exact ⟨_,.add hv,hv'⟩

theorem endOne : Ret (probeBit true tag) (e (row 0 (y blank))) :=
  r11 bend (.more (r0 _))
theorem endZero : Ret (probeBit false tag) (e (row 1 (y blank))) := by
  have t : Ret (i (o (i blank))) (a (row 0 blank)) :=
    ⟨15,by decide,fun _ => rfl⟩
  exact r11 t (.more endOne)
theorem endHigh : Ret (probeBit true (y tag)) (e (row 1 tag)) :=
  r11 (r11 (r0 (o (o (i tag)))) (.done _)) (.more (r100a ftwo))

/-- The stack has the innermost frame at its head. K and L are the
initial and terminal stacks. The last argument is the answer on which
the terminal stack is to act. -/
inductive Sweep : Stack → Bool → T → Stack → Out → Prop
  | nil0 (K) : Sweep K false blank K (a (o (y blank)))
  | nil1 (K) : Sweep K true blank K (a (o (y tag)))
  | end0 (K) : Sweep K false tag K (e (row 1 (y blank)))
  | end1 (K) : Sweep K true tag K (e (row 0 (y blank)))
  | last (K) : Sweep K true (y tag) K (e (row 1 tag))
  | low {K L d w M p} : DecJ K L → Sweep (.Q::L) d w M p →
      Sweep K d (z w) M p
  | high {K L w M p} : DecJ K L → Sweep (.Q::L) true w M p →
      Sweep K false (y w) M p
  | over {K L d w M p} : DecE K L → Sweep (pushP 4 L) d w M p →
      Sweep K true (y (bit d w)) M p
  | block {K L d k w u M p} : DecJ K L → Across d k w u →
      Sweep (front (k+1) (.Q::L)) true u M p → Sweep K d (sep k w) M p
  | slide {K n w M p} : Sweep (front n K) true w M p →
      Sweep K true (xs n w) M p

theorem sweepClean {K d w M p} (h : Sweep K d w M p) : Clean p := by
  induction h with
  | nil0 => exact .carry (vHi vBlank)
  | nil1 => exact .carry (vHi vTag)
  | end0 => exact .right 1 (vHi vBlank)
  | end1 => exact .right 0 (vHi vBlank)
  | last => exact .right 1 vTag
  | low _ _ ih | high _ _ ih | over _ _ ih | block _ _ _ ih | slide _ ih => exact ih

theorem pullXs {K n w r} (h : Probe (front n K) w r) :
    Probe K (xs n w) r := by
  have ht := pullMany (2*n) h
  rw [show 2*(2*n)=4*n by omega,padOnes] at ht
  exact ht
theorem xsB (n : Nat) (w : T) : xs n (b w) = b (xs n w) := by
  unfold b
  rw [xs_i,xs_i,xs_i]
theorem sweepProbe {K d w M p} (h : Sweep K d w M p) {r} (hr : Fold M p r) :
    Probe K (probeBit d w) r := by
  induction h with
  | nil0 K =>
    have he : probeBit false blank = b blank := by change b (o blank)=_; rw [oblank]
    rw [he]
    exact ⟨_,bend,hr⟩
  | nil1 K => exact ⟨_,btag,hr⟩
  | end0 K => exact ⟨_,endZero,hr⟩
  | end1 K => exact ⟨_,endOne,hr⟩
  | last K => exact ⟨_,endHigh,hr⟩
  | low h _ ih => exact ⟨_,digitLow _ _,h.call (pullQ (ih hr))⟩
  | high h _ ih => exact ⟨_,digitHigh _,h.call (pullQ (ih hr))⟩
  | over h _ ih => exact ⟨_,digitOver _ _,h.call (pullMany 4 (ih hr))⟩
  | @block K L d k w u M p hj hs _ ih =>
    have h' := pullXs (ih hr)
    change Probe _ (xs (k+1) (b (i u))) _ at h'
    rw [xsB] at h'
    exact ⟨_,sepShift hs,hj.call (pullQ h')⟩
  | @slide K n w M p _ ih =>
    have h' := pullXs (ih hr)
    change Probe _ (xs n (b (i w))) _ at h'
    rw [xsB,xs_i] at h'
    exact h'

def initialStack (h : Nat) := pushP (2*h+1) []

theorem initProbe {h w r} (hp : Probe (initialStack h) (probeBit true w) r) :
    Ret (shiftWord (h+1) w) r := by
  have hh := pullMany (K:=[]) (2*h+1) hp
  obtain ⟨p,hp',he⟩ := hh
  change p=r at he
  subst p
  unfold shiftWord
  rw [show 4*(h+1)+2=2*(2*h+1)+4 by omega,pad]
  exact hp'

/-- For any successful sweep a full D excursion ends in normal form. -/
theorem sweepRet {h w M p} (hs : Sweep (initialStack h) true w M p) :
    ∃ r, Ret (shiftWord (h+1) w) r ∧ Clean r := by
  obtain ⟨r,hr,hr'⟩ := foldClean M (sweepClean hs)
  exact ⟨r,initProbe (sweepProbe hs hr),hr'⟩

/-- Sufficient condition for an ordinary successor. It remains to show
that the required decrements and terminal stack condition recur. -/
theorem sweepRenew {h w M p} (hs : Sweep (initialStack h) true w M p)
    (he : EndsP M) :
    ∃ k u n m, 0 < m ∧ Value u n ∧
      run m (epoch (shiftWord (h+1) w)) = epoch (shiftWord (k+2) u) := by
  obtain ⟨r,hr,hr'⟩ := foldRow he (sweepClean hs)
  exact rowRenew (initProbe (sweepProbe hs hr)) hr'

#print axioms sweepRet
#print axioms sweepRenew
end D144
