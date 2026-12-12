import writer.Bands

/-! Compression of an unbounded sequence of down and return pairs. -/
namespace Bell295.Writer
set_option autoImplicit false

def PairWord (n x : Nat) (Q : List Nat) := [pair1 n x Q,pair2 n x Q]

theorem pair_writes {q e n x p : Nat} {Q : List Nat}
    (h : Band q e Q.sum) (hp : Q.sum%2=p)
    (bound : 16*(2*fibB n+fibB (n-1)+4) ≤ margin)
    (lo : 2 ≤ x) (hi : x ≤ fibB n) :
    Matches q margin e
      [⟨2,(p+fibB n+x+1)%2⟩,⟨1,(fibB (n-1)+fibB n+1)%2⟩]
      (PairWord n x Q) (e+3) ∧
    Band q (e+3) (Q ++ PairWord n x Q).sum ∧
    (Q ++ PairWord n x Q).sum%2 = (x+fibB (n-1))%2 := by
  have h1 := signal3 (v:=pair1 n x Q) (y':=Q.sum+pair1 n x Q)
    (p:=(p+fibB n+x+1)%2) h (by unfold pair1; omega)
    (by unfold Close pair1; omega) (by unfold Close pair1; omega)
  have h2 := signal1 (v:=pair2 n x Q) (y':=(Q ++ PairWord n x Q).sum)
    (p:=(fibB (n-1)+fibB n+1)%2) h1.2 (by unfold pair2 pair1; omega)
    (by unfold Close pair2; omega)
    (by simp only [Close,PairWord,sumCat,List.sum_cons,List.sum_nil,pair2]; omega)
  refine ⟨.cons h1.1 (.cons h2.1 (.nil _)),h2.2,?_⟩
  simp only [PairWord,sumCat,List.sum_cons,List.sum_nil,pair2]
  omega

theorem repeat_pair (k : Nat) {q e n x : Nat} {Q : List Nat}
    (h : Band q e Q.sum) (hp : Q.sum%2=(x+fibB (n-1))%2)
    (bound : 16*(2*fibB n+fibB (n-1)+4) ≤ margin)
    (hn : 2 ≤ n) (lo : 2 ≤ x) (hi : x+2*k ≤ fibB n+2) :
    ∃ vs : List Nat,
    Writes ⟨n,Q,x⟩ vs ⟨n,Q++vs,x+2*k⟩ ∧
    Matches q margin e (pairMarks ((fibB (n-1)+fibB n+1)%2) k) vs (e+3*k) ∧
    Band q (e+3*k) (Q++vs).sum ∧ (Q++vs).sum%2 = (x+fibB (n-1))%2 := by
  induction k generalizing e x Q with
  | zero =>
    refine ⟨[],?_⟩
    simp only [List.append_nil,Nat.mul_zero,Nat.add_zero,pairMarks]
    exact ⟨.done _,.nil _,h,hp⟩
  | succ k ih =>
    have high : x ≤ fibB n := by omega
    obtain ⟨mc,bs,pa⟩ := pair_writes h hp bound lo high
    have sp : ((x+fibB (n-1))%2+fibB n+x+1)%2 = (fibB (n-1)+fibB n+1)%2 := by omega
    rw [sp] at mc
    have p' : (x+fibB (n-1))%2 = (x+2+fibB (n-1))%2 := by omega
    obtain ⟨ws,step,mc',bs',pa'⟩ := ih bs (pa.trans p') (by omega) (by omega)
    have path : Writes ⟨n,Q,x⟩ (PairWord n x Q) ⟨n,Q++PairWord n x Q,x+2⟩ :=
      writeOne (Step.pair n x Q hn lo high)
    have steps := concat path step
    rw [List.append_assoc,show x+2+2*k=x+2*(k+1) by omega] at steps
    have m := chain mc mc'
    rw [List.append_assoc,show e+3+3*k=e+3*(k+1) by omega] at bs'
    rw [List.append_assoc,← p'] at pa'
    rw [show e+3+3*k=e+3*(k+1) by omega] at m
    exact ⟨_,steps,m,bs',pa'⟩

theorem first_pair (k : Nat) {q e n x p : Nat} {Q : List Nat}
    (h : Band q e Q.sum) (hp : Q.sum%2=p)
    (bound : 16*(2*fibB n+fibB (n-1)+4) ≤ margin)
    (hn : 2 ≤ n) (lo : 2 ≤ x) (hi : x+2*k ≤ fibB n) :
    ∃ vs : List Nat,
    Writes ⟨n,Q,x⟩ vs ⟨n,Q++vs,x+2+2*k⟩ ∧
    Matches q margin e (expand [.one 2 ((p+fibB n+x+1)%2),
      .one 1 ((fibB (n-1)+fibB n+1)%2),.pairs k ((fibB (n-1)+fibB n+1)%2)])
      vs (e+3+3*k) ∧
    Band q (e+3+3*k) (Q++vs).sum ∧ (Q++vs).sum%2 = (x+fibB (n-1))%2 := by
  have high : x ≤ fibB n := by omega
  obtain ⟨mc,bs,pa⟩ := pair_writes h hp bound lo high
  have p' : (x+fibB (n-1))%2 = (x+2+fibB (n-1))%2 := by omega
  obtain ⟨ws,step,mc',bs',pa'⟩ := repeat_pair k bs (pa.trans p') bound hn (by omega) (by omega)
  have path : Writes ⟨n,Q,x⟩ (PairWord n x Q) ⟨n,Q++PairWord n x Q,x+2⟩ :=
    writeOne (Step.pair n x Q hn lo high)
  have steps := concat path step
  rw [List.append_assoc] at steps bs' pa'
  have m := chain mc mc'
  refine ⟨_,steps,?_,bs',pa'.trans p'.symm⟩
  simpa only [expand,Batch.marks,List.append_nil] using m

end Bell295.Writer
