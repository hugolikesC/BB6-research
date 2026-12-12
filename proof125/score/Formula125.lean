import score.Last125
import score.WarmFacts125
import gscore.Unique

/-!
An exact compressed expression for the sum of the original entries read
before the gate. Each complete packet uses a power of two, a linear
expression and exact division by 49. The computation stops with the
first two entries of the final large row.
-/
namespace Check295.Pieces
open Bell295 Bell295.Writer Bell295.ExactSum Bell295.Leading125
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000
set_option maxHeartbeats 2200000

/-- m counts whole-packet outputs remaining before the final large row.
At zero the two outputs still needed have sum 3q − b − 1. -/
def packetSum (m : Nat) (s : Control) (q : Nat) : Nat :=
  if h : m = 0 then 3*q-s.b-1
  else match choose s with
    | none => 0
    | some (t,p) =>
      if _pos : 0 < p.count then
        let r := p.next q
        r+p.removed-q-p.raised + packetSum (m-p.count) t r
      else 0
termination_by m
decreasing_by omega

private theorem packet_step {s t : Control} {p : Packet}
    (h : choose s = some (t,p)) (pos : 0 < p.count) (m q : Nat) :
    packetSum (p.count+m) s q =
      p.next q + p.removed - q - p.raised + packetSum m t (p.next q) := by
  have nonzero : ¬ p.count+m=0 := by omega
  rw [packetSum]
  simp only [dif_neg nonzero,if_neg nonzero,h,dif_pos pos,if_pos pos,Nat.add_sub_cancel_left]

private theorem packet_zero (s : Control) (q : Nat) : packetSum 0 s q = 3*q-s.b-1 := by
  rw [packetSum]
  simp

def noParity (s : Control) := {s with p:=0}

private theorem packet_of_next {s t : Control} {a : List Batch}
    (h : s.next = some (t,a)) (hs : labels s) :
    ∃ p, choose (noParity s) = some (noParity t,p) ∧
      p.count=countMarks a ∧ 0<p.count := by
  rcases s with ⟨n,a,b,x,o,f⟩
  have lower : 1 ≤ b := by
    have := B_lower n
    simp only [labels] at hs
    omega
  simp only [Control.next] at h
  split at h
  case isFalse => cases h
  split at h
  next up =>
    cases h
    exact ⟨oneUp x,by simp only [noParity,choose,if_pos up.1],rfl,Nat.zero_lt_succ _⟩
  split at h
  next pair =>
    cases h
    refine ⟨ordinary a b x ((b-x)/2+1),?_,?_,?_⟩
    · simp only [noParity,choose,if_neg (by omega : ¬ b+2 ≤ x),
        if_pos (by omega : 2 ≤ x ∧ x ≤ b)]
      rw [show x+2*((b-x)/2+1)=x+2+2*((b-x)/2) by omega]
    · simp only [ordinary,countMarks,sizeOfBatch]; omega
    · simp only [ordinary]; omega
  cases f with
  | nil => cases h
  | cons v vs =>
    simp only [List.headD_cons,List.tail_cons] at h
    split at h
    next take =>
      cases h
      exact ⟨oneTake (2*b+a+4) v,by
        simp only [noParity,choose,if_neg (by omega : ¬ b+2 ≤ x),
          if_neg (by omega : ¬ (2≤x ∧ x≤b)),if_pos take.1],rfl,Nat.zero_lt_succ _⟩
    split at h
    case isFalse => cases h
    subst x
    have neq : ¬ 1=b+1 := by omega
    have low : ¬ b+2≤1 := by omega
    split at h
    next small =>
      cases h
      exact ⟨oneSmall a b v,by
        simp only [noParity,choose,if_neg low,if_neg (by omega : ¬ (2≤1 ∧ 1≤b)),
          if_neg neq,if_pos rfl,if_pos trivial,if_pos small],rfl,Nat.zero_lt_succ _⟩
    next noSmall =>
      split at h
      next mid =>
        cases h
        exact ⟨oneMid a v,by
          simp only [noParity,choose,if_neg low,if_neg (by omega : ¬ (2≤1 ∧ 1≤b)),
            if_neg neq,if_pos rfl,if_pos trivial,if_neg noSmall,if_pos mid],rfl,Nat.zero_lt_succ _⟩
      next noMid =>
        split at h
        next large =>
          cases h
          exact ⟨oneLarge a b v,by
            simp only [noParity,choose,if_neg low,if_neg (by omega : ¬ (2≤1 ∧ 1≤b)),
              if_neg neq,if_pos rfl,if_pos trivial,if_neg noSmall,if_neg noMid,if_pos large],rfl,Nat.zero_lt_succ _⟩
        cases h

theorem Flow.packet_sum {s t : Control} {a : List Batch} {Q : List Nat}
    (f : Flow s t a) (h : Aligned s Q) :
    ∃ E R, Writes ⟨s.n,Q,s.x⟩ E ⟨t.n,R,t.x⟩ ∧ Aligned t R ∧
      E.length=countMarks a ∧
      ∀ m, packetSum (countMarks a+m) (noParity s) Q.sum =
        E.sum + packetSum m (noParity t) R.sum := by
  induction f generalizing Q with
  | done =>
    refine ⟨[],Q,.done _,h,rfl,?_⟩
    intro m
    simp [countMarks]
  | @next s t u a b step _ ih =>
    obtain ⟨p,hc,sz,pos⟩ := packet_of_next step ⟨h.1,h.2.1,h.2.2.1⟩
    obtain ⟨E,R,path,acc,aligned⟩ := choose_ok (s:=noParity s) (Q:=Q) h hc
    obtain ⟨F,U,rest,final,len,eq⟩ := ih aligned
    obtain ⟨q,emit⟩ := acc.update
    refine ⟨_,U,path.trans rest,final,?_,?_⟩
    · rw [List.length_append,acc.len,sz,len,countMarks_append]
    · intro m
      rw [countMarks_append,Nat.add_assoc,← sz,packet_step hc pos,q,emit,eq,
        raw_sum_append,Nat.add_assoc]

def LargeReady (s : Control) : Prop :=
  let z := 2*s.b+s.a+4
  let v := s.front.headD 0
  s.x = 1 ∧ s.front ≠ [] ∧ z+1 ≤ v ∧ v+2 ≤ 2*z

private theorem finish_packet {s : Control} {Q : List Nat}
    (aligned : Aligned s Q) (good : LargeReady s) :
    ∃ X Y t, Writes ⟨s.n,Q,s.x⟩ (X++Y) t ∧ X.length = 2 ∧ Y.length = 2 ∧
      X.sum = packetSum 0 s Q.sum := by
  rcases s with ⟨n,a,b,x,p,front⟩
  simp only [Aligned] at aligned
  obtain ⟨hn,rfl,rfl,tail,rfl⟩ := aligned
  cases front with
  | nil => exact False.elim (good.2.1 rfl)
  | cons v vs =>
    simp only [LargeReady,List.headD_cons,←nextZ hn] at good
    obtain ⟨rfl,_,lo,hi⟩ := good
    refine ⟨[enter1 v (vs++tail),enter2 n v (vs++tail)],
      [exit2 n v (vs++tail),return2 n v (vs++tail)],_,
      writeOne (.large n v _ hn lo hi),rfl,rfl,?_⟩
    have inc : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
    simp only [packet_zero,List.cons_append,List.sum_cons,List.sum_nil,enter2,enter1]
    omega

private theorem last_packets {s : Control} {i c k value : Nat}
    (ready : LastPairs s i c k value) :
    ∃ u t p q, choose (noParity s) = some (u,p) ∧ choose u = some (t,q) ∧
      0 < p.count ∧ q.count=1 ∧ i+p.count+5=c ∧ LargeReady t := by
  let j := (s.b-s.x)/2+1
  let u := {noParity s with x:=s.b+2}
  let t := {u with n:=s.n+1,a:=s.b,b:=s.a+s.b+2,x:=1}
  obtain ⟨lo,eq,_,total,len,l,h,_⟩ := ready
  change s.x+2*j=s.b+2 at eq
  change i+2*j+5=c at total
  have pos : 0<j := by unfold j; omega
  refine ⟨u,t,ordinary s.a s.b s.x j,oneUp (s.b+2),?_,?_,?_,rfl,total,?_⟩
  · have le : s.x ≤ s.b := by omega
    simp only [noParity,choose,if_neg (by omega : ¬ s.b+2≤s.x),if_pos (And.intro lo le)]
    unfold j at eq
    rw [eq]
    rfl
  · simp only [choose,u,t,noParity,if_pos (Nat.le_refl _)]
    rw [show s.b+2-s.b-1=1 by omega]
  · change 0<2*j; omega
  · have nonempty : s.front ≠ [] := by intro e; simp [e] at len
    simp only [LargeReady,t,u,noParity]
    exact ⟨trivial,nonempty,by omega,by omega⟩


private theorem from_packets {s u t : Control} {p q : Packet} {Q : List Nat}
    (aligned : Aligned s Q) (a : choose s=some (u,p)) (b : choose u=some (t,q))
    (pos : 0<p.count) (size : q.count=1) (last : LargeReady t) :
    ∃ X Y z, Writes ⟨s.n,Q,s.x⟩ (X++Y) z ∧ X.length=p.count+3 ∧ Y.length=2 ∧
      X.sum=packetSum (p.count+1) s Q.sum := by
  obtain ⟨E,R,w,acc,h⟩ := choose_ok aligned a
  obtain ⟨F,U,w',acct,h'⟩ := choose_ok h b
  obtain ⟨X,Y,z,final,xl,yl,xs⟩ := finish_packet h' last
  have path := (w.trans w').trans final
  rw [← List.append_assoc (E++F) X Y] at path
  refine ⟨_,_,_,path,?_,yl,?_⟩
  · rw [List.length_append,List.length_append,acc.len,acct.len,size,xl]
  · have edge := packet_step b (by omega) 0 R.sum
    rw [size,Nat.add_zero,acct.update.1,acct.update.2] at edge
    rw [packet_step a pos,acc.update.1,acc.update.2,edge,
      raw_sum_append,raw_sum_append,xs,Nat.add_assoc]

private theorem BeforePairs.outputs {p : Point} {old : List Nat} {c k value : Nat}
    (h : BeforePairs p old c k value)
    (init : p.s.n=18 ∧ p.s.x=8850 ∧ p.i=0 ∧ p.s.front=[])
    (beginning : Represents baseSum 0 (fill p.s old) anchor.cfg.Q) :
    ∃ X Y z, Writes Bell295.Leading125.checkpoint (X++Y) z ∧ X.length+2=c ∧ Y.length=2 ∧
      X.sum=packetSum (c-4) (noParity (fill p.s old)) baseSum := by
  obtain ⟨t,a,f,ready⟩ := h
  rw [init.2.2.1,Nat.zero_add] at ready
  obtain ⟨hn,ha,hb,_,_,align⟩ := beginning
  obtain ⟨E,Q,w,ht,le,eq⟩ := f.packet_sum (Q:=anchor.cfg.Q) ⟨hn,ha,hb,align⟩
  change Writes ⟨p.s.n,anchor.cfg.Q,p.s.x⟩ E _ at w
  rw [init.1,init.2.1] at w
  obtain ⟨u,v,r,_,hc,hz,pos,size,total,large⟩ := last_packets ready
  obtain ⟨X,Y,z,tail,lx,ly,xs⟩ := from_packets (s:=noParity t) (Q:=Q) ht hc hz pos size large
  have path := w.trans tail
  rw [← List.append_assoc] at path
  refine ⟨_,_,_,path,?_,ly,?_⟩
  · rw [List.length_append,le,lx]
    omega
  · rw [show c-4=countMarks a+(r.count+1) by omega,← setup.2,eq,raw_sum_append,xs]

private theorem warm_value {s : Queue} {out : List Nat} {q : Nat}
    (w : Writes seed125 out s) (count : out.length=20480)
    (len : s.Q.length=20476) (sum : s.Q.sum=q) (reg : fibB (s.n+1)+s.x=26559) :
    (seed125.Q++out).sum=q+6059 := by
  have h := w.ledger
  rw [show potential seed125=107 by rfl,potential,reg,sum,len,count] at h
  rw [raw_sum_append,show seed125.Q.sum=91 by rfl]
  omega

theorem warm_total : (seed125.Q++warmOutputs).sum = baseSum+6059 :=
  warm_value (s:=Bell295.Leading125.checkpoint) setup.1 anchor_facts.2.2.2.2
    checkpoint_length setup.2 (by decide +kernel)

def consumedSum (s : Control) (c : Nat) :=
  baseSum+6059 + packetSum (c-4) (noParity s) baseSum

theorem BeforePairs.value {p : Point} {old E vs : List Nat} {s : Queue} {c k value : Nat}
    (h : BeforePairs p old c k value)
    (init : p.s.n=18 ∧ p.s.x=8850 ∧ p.i=0 ∧ p.s.front=[])
    (beginning : Represents baseSum 0 (fill p.s old) anchor.cfg.Q)
    (full : Writes seed125 E s)
    (hist : seed125.Q++E=(seed125.Q++warmOutputs++vs)++s.Q)
    (size : vs.length+2=c) :
    (seed125.Q++warmOutputs++vs).sum=consumedSum (fill p.s old) c := by
  obtain ⟨X,Y,t,short,len,ly,xs⟩ := h.outputs init beginning
  have valid : Valid s := full.valid (by simp [Valid,seed125] <;> omega)
  have back : Y.length ≤ s.Q.length := Nat.le_trans (by omega : Y.length ≤ 4) valid.2.2.2.1
  have eq := writes_agree short (post_anchor full hist) (by omega) back
  rw [← eq,raw_sum_append,warm_total,xs]
  rfl

#print axioms Flow.packet_sum
#print axioms BeforePairs.value
end Check295.Pieces
