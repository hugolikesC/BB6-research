import score.WarmFacts125
import score.Last125
import gscore.Unique

/-!
Only a suffix of the producer matters for the low bits of the consumed
sum. The last long run of pairs removes the dependence on its starting
sum modulo 2^(3*k). The ledger recovers the accumulated emissions from
this one final live sum, even though the read stops halfway through the
large row.
-/
namespace Bell295.Low125
open Bell295.Writer Bell295.ExactSum Bell295.Leading125
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000
set_option maxHeartbeats 2000000

structure Past (X : List Nat) (k value : Nat) : Prop where
  bound : ∀ v ∈ X, 2*v ≤ X.sum+X.length+8626
  mass : ∃ z, 49*X.sum+(49*(X.length+8626)+value) = 36+2^(3*k)*z

private theorem le_sum {v : Nat} {L : List Nat} (h : v ∈ L) : v ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    · have := ih mem; omega

private theorem issued {s t : Queue} {E : List Nat} (w : Writes s E t) :
    ∀ v ∈ E, v ≤ t.Q.sum := by
  induction w with
  | done => simp
  | next st tail ih =>
    intro v h
    rcases List.mem_append.mp h with head|later
    · exact Nat.le_trans (le_sum head) (Nat.le_trans st.emission_bound.2 tail.sum_monotone)
    · exact ih v later

theorem final_pairs {n x j k v : Nat} (R : List Nat) (hn : 3 ≤ n)
    (lo : 2 ≤ x) (exactEnd : x+2*j = fibB n+2) (enough : k ≤ j) :
    ∃ F, Writes ⟨n,v::R,x⟩ F ⟨n+1,v::(R++F),1⟩ ∧ F.length=2*j+1 ∧
      residueAt ⟨n+1,v::(R++F),1⟩ k := by
  obtain ⟨E,w,data⟩ := Bell295.ExactSum.many j (v::R) (by omega : 2 ≤ n) lo (Nat.le_of_eq exactEnd)
  rw [exactEnd] at w
  let Q := (v::R)++E
  let y := upV Q (fibB n+2)
  have up := writeOne (Step.up n (fibB n+2) Q (by omega) (by omega))
  rw [show fibB n+2-fibB n-1=1 by omega] at up
  have eq : v::(R++(E++[y])) = Q ++ [y] := by unfold Q; simp [List.append_assoc]
  refine ⟨E++[y],?_,?_,?_⟩
  · rw [eq]
    exact w.trans up
  · rw [List.length_append,data.len] <;> rfl
  · rw [eq]
    have div : 2^(3*k) ∣ 49*Q.sum + (fee (fibB (n-1)) (fibB n) x + 42*j) := by
      let u := 49*(v::R).sum + fee (fibB (n-1)) (fibB n) x
      refine ⟨2^(3*j-3*k)*u,?_⟩
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le (by omega : 3*k ≤ 3*j)]
      exact data.scales
    obtain ⟨u,hu⟩ := div
    refine ⟨2*u,?_⟩
    change 49*(Q++[y]).sum + 21*fibB n + 14*fibB (n-1) = _
    rw [Nat.mul_left_comm (2^(3*k)) 2,← hu,raw_sum_append,List.sum_cons,List.sum_nil]
    unfold y upV fee
    omega

/-- The count c includes the two unread items. -/
theorem last_large {n k v c value : Nat} {Q E : List Nat}
    (hn : 3 ≤ n) (lo : fibB (n+3)+1 ≤ v) (hi : v+2 ≤ 2*fibB (n+3))
    (sig : 35*fibB n+56*fibB (n-1)=value)
    (w : Writes seed125 E ⟨n+1,v::Q,1⟩) (res : residueAt ⟨n+1,v::Q,1⟩ k)
    (e : E.length=c+20476) (l : (v::Q).length=c+11858) :
    ∃ X Y t, Writes seed125 (X++Y) t ∧ X.length=c+20478 ∧ Y.length=2 ∧
      Past (seed125.Q++X) k value := by
  let x := enter1 v Q
  let y := enter2 (n+1) v Q
  let X := E++[x,y]
  let D := seed125.Q++X
  have row := writeOne (Step.large (n+1) v Q (by omega) lo hi)
  have path := w.trans row
  change Writes seed125 (E++([x,y]++[exit2 (n+1) v Q,return2 (n+1) v Q])) _ at path
  rw [← List.append_assoc] at path
  have cnt : X.length=c+20478 := by simp only [X,List.length_append,List.length_cons,List.length_nil]; omega
  have b : fibB (n+1) ≤ fibB (n+3) := by rw [fibB]; omega
  have total : 4*(v::Q).sum + fibB n = D.sum+D.length+8626 := by
    have ledger := w.ledger
    change fibB (n+1+1)+1+(v::Q).sum+(v::Q).length=107+E.sum+2*E.length at ledger
    have step : fibB (n+1+1) = fibB (n+1)+fibB n+2 := rfl
    have mass : D.sum = 91+ (E.sum+(x+y)) := by
      unfold D X
      rw [raw_sum_append,raw_sum_append,List.sum_cons,List.sum_cons,List.sum_nil,Nat.add_zero] <;> rfl
    have len : D.length=4+X.length := by unfold D; rw [List.length_append] <;> rfl
    simp only [x,y,enter1,enter2,List.sum_cons] at mass ledger ⊢
    omega
  refine ⟨X,_,_,path,cnt,rfl,?_,?_⟩
  · intro z hz
    have bot : z ≤ 2*(v::Q).sum := by
      rcases List.mem_append.mp hz with initial|later
      · exact Nat.le_trans (le_sum initial) (Nat.le_trans w.sum_monotone (by change (v::Q).sum ≤ 2*(v::Q).sum; omega))
      rcases List.mem_append.mp later with prev|last
      · exact Nat.le_trans (issued w _ prev) (by change (v::Q).sum ≤ 2*(v::Q).sum; omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at last
      simp only [x,y,enter1,enter2,List.sum_cons] at last ⊢
      omega
    change 2*z ≤ D.sum+D.length+8626
    omega
  · obtain ⟨z,hz⟩ := res
    change 49*(v::Q).sum+21*fibB n+14*fibB (n-1)=9+2^(3*k)*z at hz
    refine ⟨4*z,?_⟩
    change 49*D.sum+(49*(D.length+8626)+value) = _
    rw [Nat.mul_left_comm (2^(3*k)) 4]
    omega

theorem identify {c k value : Nat} {X Y E vs : List Nat} {s t : Queue}
    (short : Writes seed125 (X++Y) t) (count : X.length=c+20478) (last : Y.length=2)
    (prior : Past (seed125.Q++X) k value)
    (full : Writes seed125 E s)
    (hist : seed125.Q++E=(seed125.Q++warmOutputs++vs)++s.Q)
    (size : vs.length+2=c) : Past (seed125.Q++warmOutputs++vs) k value := by
  have len : X.length=(warmOutputs++vs).length := by
    rw [List.length_append,anchor_facts.2.2.2.2,count,← size]
    omega
  have valid : Valid s := full.valid (by simp [Valid,seed125] <;> omega)
  have back : Y.length ≤ s.Q.length := Nat.le_trans (by omega : Y.length ≤ 4) valid.2.2.2.1
  have path : E=(warmOutputs++vs)++s.Q := by
    symm
    apply tail_eq (u:=seed125.Q)
    simp only [List.append_assoc] at hist ⊢
    exact hist.symm
  rw [path] at full
  have eq := writes_agree short full len back
  rw [List.append_assoc,← eq]
  exact prior

#print axioms final_pairs
#print axioms last_large
end Bell295.Low125

namespace Check295.Pieces
open Bell295 Bell295.Leading125 Bell295.Low125 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 50000
set_option exponentiation.threshold 20000
set_option maxHeartbeats 2000000

private theorem from_front {t : Control} {R G : List Nat} {c k value : Nat}
    (len : R.length=11861) (start : labels t)
    (path : Writes Bell295.Leading125.checkpoint G (concrete t (R++G)))
    (ready : LastPairs t G.length c k value) :
    ∃ X Y u, Writes seed125 (X++Y) u ∧ X.length=c+20478 ∧ Y.length=2 ∧
      Past (seed125.Q++X) k value := by
  rcases t with ⟨n,aa,bb,x,o,f⟩
  simp only [labels] at start
  obtain ⟨hn,rfl,rfl⟩ := start
  cases f with
  | nil =>
    simp only [LastPairs,List.length_nil] at ready
    omega
  | cons v vs =>
    simp only [LastPairs,List.length_cons,List.headD_cons] at ready
    obtain ⟨lo,eq,bound,num,single,low,high,sig⟩ := ready
    have : vs=[] := by
      cases vs with
      | nil => rfl
      | cons _ _ => simp only [List.length_cons] at single; omega
    subst vs
    have nz : fibB (n+3)=3*fibB n+2*fibB (n-1)+8 := by
      have a := nextF hn
      have b := nextZ hn
      have d : fibB (n+3)=fibB (n+2)+fibB (n+1)+2 := rfl
      omega
    rw [← nz] at low high
    obtain ⟨F,w,size,res⟩ := final_pairs (v:=v) (R++G) hn lo eq bound
    have warmPath : Writes seed125 warmOutputs Bell295.Leading125.checkpoint := setup.1
    apply last_large hn low high sig ((warmPath.trans path).trans w) res
    · rw [List.length_append,List.length_append,anchor_facts.2.2.2.2]
      omega
    · rw [List.length_cons,List.length_append,List.length_append]
      omega

theorem BeforePairs.mass {p : Point} {old E vs : List Nat} {s : Queue} {c k value : Nat}
    (h : BeforePairs p old c k value)
    (init : p.s.n=18 ∧ p.s.x=8850 ∧ p.i=0 ∧ p.s.front=[])
    (beginning : Represents baseSum 0 (fill p.s old) anchor.cfg.Q)
    (len : old.length=8615) (full : Writes seed125 E s)
    (hist : seed125.Q++E=(seed125.Q++warmOutputs++vs)++s.Q)
    (size : vs.length+2=c) : Past (seed125.Q++warmOutputs++vs) k value := by
  obtain ⟨t,a,f,ready⟩ := h
  obtain ⟨hn,ha,hb,_,_,R,eq⟩ := beginning
  have rlen : R.length = 11861 := by
    have w : anchor.cfg.Q.length=20476 := checkpoint_length
    rw [eq,List.length_append] at w
    simp only [fill,init.2.2.2,List.nil_append,len] at w
    omega
  obtain ⟨last,G,path,count⟩ := f.concrete_path ⟨hn,ha,hb⟩ R
  have beg : concrete (fill p.s old) R = Bell295.Leading125.checkpoint := by
    change Queue.mk p.s.n ((fill p.s old).front++R) p.s.x = _
    rw [← eq,init.1,init.2.1] <;> rfl
  rw [beg] at path
  rw [init.2.2.1,Nat.zero_add,← count] at ready
  obtain ⟨X,Y,u,short,cnt,back,past⟩ := from_front rlen last path ready
  exact identify short cnt back past full hist size

#print axioms BeforePairs.mass
end Check295.Pieces
