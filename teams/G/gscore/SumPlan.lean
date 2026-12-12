import writer.Certificate
import score.Prefix295

/-!
A compressed expression for the original consumed sum. Each packet can
be evaluated from four small coefficients and a binary shift, even when
the number of ordinary pairs in it is far too large to traverse.
-/
namespace Bell295.ExactSum
open Writer
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

/-- 49 S' + minus = 2^bits (49 S + inner) + plus. `removed` and `raised`
record changes to old entries, which are absent from the original output sum. -/
structure Packet where
  count : Nat
  bits : Nat
  inner : Nat
  plus : Nat
  minus : Nat
  removed : Nat
  raised : Nat

def fee (a b x : Nat) := 7*(2*b+a+3*x-4)+6

def ordinary (a b x k : Nat) : Packet :=
  ⟨2*k,3*k,fee a b x,0,fee a b x + 42*k,0,0⟩

def oneUp (x : Nat) : Packet := ⟨1,1,0,49*(x-1),0,0,0⟩
def oneTake (z v : Nat) : Packet := ⟨1,1,0,49*z,49*v,v,0⟩
def oneSmall (a b v : Nat) : Packet := ⟨2,3,0,49*(2*b+a),49*(4*v),0,1⟩
def oneMid (a v : Nat) : Packet := ⟨2,3,0,49*a,49*(2*v),0,1⟩
def oneLarge (a b v : Nat) : Packet := ⟨4,6,0,49*a,49*(14*b+8*v+22),0,1⟩

def Packet.next (p : Packet) (S : Nat) :=
  (2^p.bits * (49*S + p.inner) + p.plus - p.minus) / 49

def count : List Packet → Nat
| [] => 0
| p::ps => p.count + count ps

/-- Live sum and total original emissions of this packet sequence. -/
def eval : List Packet → Nat → Nat × Nat
| [],q => (q,0)
| p::ps,q =>
  let r := p.next q
  let z := eval ps r
  (z.1,r+p.removed-q-p.raised+z.2)

structure Accounts (p : Packet) (q r : Nat) (E : List Nat) : Prop where
  len : E.length = p.count
  scales : 49*r + p.minus = 2^p.bits * (49*q + p.inner) + p.plus
  adds : r + p.removed = q + E.sum + p.raised

theorem Accounts.update {p : Packet} {q r : Nat} {E : List Nat} (h : Accounts p q r E) :
    p.next q = r ∧ r+p.removed-q-p.raised = E.sum := by
  obtain ⟨_,a,b⟩ := h
  unfold Packet.next
  omega

theorem many (k : Nat) {n x : Nat} (Q : List Nat) (hn : 2 ≤ n) (hx : 2 ≤ x)
    (hi : x+2*k ≤ fibB n+2) :
    ∃ E, Writes ⟨n,Q,x⟩ E ⟨n,Q++E,x+2*k⟩ ∧
      Accounts (ordinary (fibB (n-1)) (fibB n) x k) Q.sum (Q++E).sum E := by
  induction k generalizing x Q with
  | zero =>
    refine ⟨[],?_,?_⟩
    · simp only [List.append_nil,Nat.mul_zero,Nat.add_zero]
      exact .done _
    · constructor <;> simp [ordinary]
  | succ k ih =>
    let a := fibB (n-1)
    let b := fibB n
    let out := PairWord n x Q
    have le : x ≤ fibB n := by omega
    have shift : fee a b (x+2) = fee a b x + 42 := by unfold fee; omega
    have first : 49*(Q++out).sum + fee a b (x+2) = 8*(49*Q.sum + fee a b x) := by
      simp only [a,b,out,fee,PairWord,raw_sum_append,List.sum_cons,List.sum_nil,pair2,pair1]
      omega
    obtain ⟨E,path,data⟩ := ih (x:=x+2) (Q++out) (by omega) (by omega)
    have one : Writes ⟨n,Q,x⟩ out ⟨n,Q++out,x+2⟩ := writeOne (.pair n x Q hn hx le)
    have both := one.trans path
    rw [List.append_assoc,show x+2+2*k=x+2*(k+1) by omega] at both
    refine ⟨_,both,?_,?_,?_⟩
    · rw [List.length_append,data.len]
      change 2 + 2*k = 2*(k+1)
      omega
    · have sc : 49*(Q++out++E).sum + (fee a b (x+2) + 42*k) =
          2^(3*k) * (49*(Q++out).sum + fee a b (x+2)) + 0 := data.scales
      rw [first,shift,List.append_assoc] at sc
      change 49*(Q++(out++E)).sum + (fee a b x + 42*(k+1)) =
        2^(3*(k+1)) * (49*Q.sum + fee a b x) + 0
      rw [show 3*(k+1)=3*k+3 by omega,Nat.pow_add,Nat.mul_assoc]
      rw [show (2:Nat)^3 = 8 by decide]
      omega
    · simp only [ordinary,raw_sum_append,Nat.add_zero]

/-- The control never needs the live sum when choosing an instruction. -/
def choose (s : Control) : Option (Control × Packet) :=
  let a := s.a
  let b := s.b
  let x := s.x
  let z := 2*b+a+4
  if b+2 ≤ x then
    some ({s with n:=s.n+1, a:=b, b:=a+b+2, x:=x-b-1},oneUp x)
  else if 2 ≤ x ∧ x ≤ b then
    let k := (b-x)/2+1
    some ({s with x:=x+2*k},ordinary a b x k)
  else match s.front with
    | [] => none
    | v::vs =>
      if x=b+1 then some ({s with x:=v+b+3,front:=vs},oneTake z v)
      else if x=1 then
        let r := {s with x:=2,front:=(v+1)::vs}
        if v<b then some (r,oneSmall a b v)
        else if b+2 ≤ v ∧ v+2 ≤ z then some (r,oneMid a v)
        else if z+1 ≤ v ∧ v+2 ≤ 2*z then some ({r with x:=4},oneLarge a b v)
        else none
      else none

def plan : Nat → Control → Option (Control × List Packet)
 | 0, s => some (s,[])
 | k+1, s => do
   let (t,p) ← choose s
   let (u,rest) ← plan k t
   return (u,p::rest)

def Aligned (s : Control) (Q : List Nat) :=
  3 ≤ s.n ∧ s.a=fibB (s.n-1) ∧ s.b=fibB s.n ∧ ∃ tail, Q=s.front ++ tail

private theorem stay (v : Nat) (vs Q extra : List Nat) :
    ∃ tail, v::(vs ++ Q ++ extra) = (v::vs) ++ tail :=
  ⟨Q++extra,by simp⟩

theorem choose_ok {s t : Control} {Q : List Nat} {p : Packet}
    (hs : Aligned s Q) (h : choose s = some (t,p)) :
    ∃ E R, Writes ⟨s.n,Q,s.x⟩ E ⟨t.n,R,t.x⟩ ∧
      Accounts p Q.sum R.sum E ∧ Aligned t R := by
  rcases s with ⟨n,a,b,x,o,front⟩
  simp only [Aligned] at hs
  obtain ⟨hn,rfl,rfl,tail,rfl⟩ := hs
  simp only [choose] at h
  split at h
  next up =>
    cases h
    refine ⟨_,_,writeOne (.up n x _ (by omega) up),?_,?_,?_,?_,_,List.append_assoc _ _ _⟩
    · constructor <;> simp only [oneUp,raw_sum_append,List.length_cons,List.length_nil,
          List.sum_cons,List.sum_nil,upV] <;> omega
    · dsimp; omega
    · simp
    · simp only [nextF hn]; omega
  split at h
  next pair =>
    cases h
    obtain ⟨E,path,acc⟩ := many ((fibB n-x)/2+1) (front++tail) (by omega : 2 ≤ n) pair.1 (by omega)
    exact ⟨_,_,path,acc,hn,rfl,rfl,_,List.append_assoc _ _ _⟩
  cases front with
  | nil => contradiction
  | cons v vs =>
    simp only [List.cons_append] at *
    simp only [← nextZ hn] at h
    split at h
    next take =>
      subst x
      cases h
      refine ⟨_,_,writeOne (.take n v _ (by omega)),?_,hn,rfl,rfl,_,List.append_assoc _ _ _⟩
      constructor <;> simp only [oneTake,nextZ hn,raw_sum_append,List.length_cons,
        List.length_nil,List.sum_cons,List.sum_nil,takeV] <;> omega
    split at h
    case isFalse => contradiction
    subst x
    split at h
    next small =>
      have lower := B_lower n
      cases h
      refine ⟨_,_,writeOne (.small n v _ hn small),?_,hn,rfl,rfl,stay _ _ _ _⟩
      constructor <;> simp only [oneSmall,raw_sum_append,List.length_cons,List.length_nil,
        List.sum_cons,List.sum_nil,small2,small1] <;> omega
    split at h
    next mid =>
      cases h
      refine ⟨_,_,writeOne (.mid n v _ hn mid.1 mid.2),?_,hn,rfl,rfl,stay _ _ _ _⟩
      constructor <;> simp only [oneMid,nextF hn,raw_sum_append,List.length_cons,List.length_nil,
        List.sum_cons,List.sum_nil,exit1,enter1] <;> omega
    split at h
    next large =>
      cases h
      refine ⟨_,_,writeOne (.large n v _ hn large.1 large.2),?_,hn,rfl,rfl,stay _ _ _ _⟩
      constructor <;> simp only [oneLarge,raw_sum_append,List.length_cons,List.length_nil,
        List.sum_cons,List.sum_nil,return2,exit2,enter2,enter1] <;> omega
    contradiction

theorem plan_ok {k : Nat} {s t : Control} {Q : List Nat} {ps : List Packet}
    (hs : Aligned s Q) (h : plan k s = some (t,ps)) :
    ∃ E R, Writes ⟨s.n,Q,s.x⟩ E ⟨t.n,R,t.x⟩ ∧
      E.length = count ps ∧ eval ps Q.sum = (R.sum,E.sum) ∧ Aligned t R := by
  induction k generalizing s Q ps with
  | zero =>
    simp only [plan,Option.some.injEq] at h
    cases h
    exact ⟨[],Q,.done _,rfl,rfl,hs⟩
  | succ k ih =>
    rw [plan] at h
    cases g : choose s with
    | none => rw [g] at h; contradiction
    | some ans =>
      rcases ans with ⟨r,p⟩
      rw [g] at h
      obtain ⟨E,R,path,acc,hr⟩ := choose_ok hs g
      change (plan k r).bind (fun z => some (z.1,p::z.2)) = some (t,ps) at h
      cases g' : plan k r with
      | none => rw [g'] at h; contradiction
      | some rest =>
        rcases rest with ⟨u,xs⟩
        rw [g'] at h
        cases h
        obtain ⟨F,U,steps,len,eq,hu⟩ := ih hr g'
        obtain ⟨upd,hout⟩ := acc.update
        refine ⟨_,_,path.trans steps,?_,?_,hu⟩
        · rw [List.length_append,acc.len,len,count]
        · rw [eval,upd,eq,raw_sum_append]
          simp only [hout]

#print axioms plan_ok
end Bell295.ExactSum
