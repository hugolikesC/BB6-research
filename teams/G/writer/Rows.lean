import writer.Pairs

/-! One-step writer checks. These use the queue rows directly. -/
namespace Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem nextF {n : Nat} (hn : 3≤n) :
    fibB (n+1)=fibB n+fibB (n-1)+2 := by
  cases n
  · omega
  · rfl

theorem nextZ {n : Nat} (hn : 3≤n) :
    fibB (n+2)=2*fibB n+fibB (n-1)+4 := by
  rw [fibB,nextF hn]
  omega

theorem bound_up {q e x p : Nat} {Q : List Nat} (h : Band q e Q.sum)
    (hp : Q.sum%2=p) (lo : 2 ≤ x) (hx : x ≤ margin) :
    Matches q margin e [⟨1,(p+x+1)%2⟩] [upV Q x] (e+1) ∧
    Band q (e+1) (Q++[upV Q x]).sum ∧ (Q++[upV Q x]).sum%2=(x+1)%2 := by
  have cv := signal1 (v:=upV Q x) (y':=(Q++[upV Q x]).sum) (p:=(p+x+1)%2)
    h (by unfold upV; omega) (by unfold Close upV; omega)
    (by simp only [Close,sumCat,List.sum_cons,List.sum_nil,upV]; omega)
  refine ⟨.cons cv.1 (.nil _),cv.2,?_⟩
  simp only [sumCat,List.sum_cons,List.sum_nil,upV]
  omega

theorem bound_take {q e n v p : Nat} {Q : List Nat} (h : Band q e (v::Q).sum)
    (hp : (v::Q).sum%2=p) (hv : v≤margin) (hz : fibB (n+2) ≤ margin) :
    Matches q margin e [⟨1,(p+fibB (n+2))%2⟩] [takeV n v Q] (e+1) ∧
    Band q (e+1) (Q++[takeV n v Q]).sum ∧
    (Q++[takeV n v Q]).sum%2=(fibB (n+2)+v)%2 := by
  simp only [List.sum_cons] at h hp
  have cv := signal1 (v:=takeV n v Q) (y':=(Q++[takeV n v Q]).sum)
    (p:=(p+fibB (n+2))%2)
    h (by unfold takeV; omega) (by unfold Close takeV; omega)
    (by simp only [Close,sumCat,List.sum_cons,List.sum_nil,takeV]; omega)
  refine ⟨.cons cv.1 (.nil _),cv.2,?_⟩
  simp only [sumCat,List.sum_cons,List.sum_nil,takeV]
  omega

theorem bound_small {q e n v p : Nat} {Q : List Nat} (h : Band q e (v::Q).sum)
    (hp : (v::Q).sum%2=p) (hn : 3≤n) (hv : v<fibB n)
    (bound : 16*(2*fibB n+fibB (n-1)+4) ≤ margin) :
    Matches q margin e [⟨2,(p+fibB n)%2⟩,⟨1,(fibB (n-1)+fibB n+1)%2⟩]
      [small1 n v Q,small2 n v Q] (e+3) ∧
    Band q (e+3) ((v+1)::(Q++[small1 n v Q,small2 n v Q])).sum ∧
    ((v+1)::(Q++[small1 n v Q,small2 n v Q])).sum%2=fibB (n-1)%2 := by
  simp only [List.sum_cons] at h hp
  have lb : 2 ≤ fibB n := by
    rcases n with _ | _ | n
    · omega
    · omega
    · rw [fibB]; omega
  have cv := signal3 (v:=small1 n v Q) (y':=v+1+Q.sum+small1 n v Q)
    (p:=(p+fibB n)%2) h (by unfold small1; omega) (by unfold Close small1; omega)
    (by unfold Close small1; omega)
  have cw := signal1 (v:=small2 n v Q)
    (y':=((v+1)::(Q++[small1 n v Q,small2 n v Q])).sum)
    (p:=(fibB (n-1)+fibB n+1)%2)
    cv.2 (by unfold small2 small1; omega) (by unfold Close small2; omega)
    (by simp only [Close,List.sum_cons,sumCat,List.sum_nil,small2]; omega)
  refine ⟨.cons cv.1 (.cons cw.1 (.nil _)),cw.2,?_⟩
  simp only [List.sum_cons,sumCat,List.sum_nil,small2]
  omega

theorem bound_mid {q e n v p : Nat} {Q : List Nat} (h : Band q e (v::Q).sum)
    (hp : (v::Q).sum%2=p) (hn : 3 ≤ n)
    (lo : fibB n+2 ≤ v) (hi : v+2 ≤ fibB (n+2))
    (bound : 16*(2*fibB n+fibB (n-1)+4) ≤ margin) :
    Matches q margin e [⟨1,p⟩,⟨2,(fibB (n-1)+1)%2⟩] [enter1 v Q,exit1 n v Q] (e+3) ∧
    Band q (e+3) ((v+1)::(Q++[enter1 v Q,exit1 n v Q])).sum ∧
    ((v+1)::(Q++[enter1 v Q,exit1 n v Q])).sum%2=fibB (n-1)%2 := by
  have c := nextF hn
  have z := nextZ hn
  simp only [List.sum_cons] at h hp
  have cv := signal1 (v:=enter1 v Q) (y':=Q.sum + enter1 v Q) (p:=p)
    h hp (by unfold Close enter1; omega) (by unfold Close enter1; omega)
  have cw := signal3 (v:=exit1 n v Q) (y':=((v+1)::(Q++[enter1 v Q,exit1 n v Q])).sum)
    (p:=(fibB (n-1)+1)%2) cv.2 (by unfold exit1 enter1; omega)
    (by unfold Close exit1; omega)
    (by simp only [Close,List.sum_cons,sumCat,List.sum_nil,exit1]; omega)
  refine ⟨.cons cv.1 (.cons cw.1 (.nil _)),cw.2,?_⟩
  simp only [List.sum_cons,sumCat,List.sum_nil,exit1,enter1]
  omega

theorem bound_large {q e n v p : Nat} {Q : List Nat} (h : Band q e (v::Q).sum)
    (hp : (v::Q).sum%2=p) (hn : 3 ≤ n)
    (lo : fibB (n+2)+1 ≤ v) (hi : v+2 ≤ 2*fibB (n+2))
    (bound : 16*(2*fibB n+fibB (n-1)+4) ≤ margin) :
    Matches q margin e [⟨1,p⟩,⟨1,(fibB n+1)%2⟩,⟨3,1⟩,⟨1,(fibB (n-1)+fibB n+1)%2⟩]
      [enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q] (e+6) ∧
    Band q (e+6) ((v+1)::(Q++[enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q])).sum ∧
    ((v+1)::(Q++[enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q])).sum%2=fibB (n-1)%2 := by
  have z := nextZ hn
  simp only [List.sum_cons] at h hp
  have c1 := signal1 (v:=enter1 v Q) (y':=Q.sum + enter1 v Q) (p:=p)
    h hp (by unfold Close enter1; omega) (by unfold Close enter1; omega)
  have c2 := signal1 (v:=enter2 n v Q) (y':=Q.sum + enter1 v Q + enter2 n v Q)
    (p:=(fibB n+1)%2) c1.2 (by unfold enter2 enter1; omega)
    (by unfold Close enter2; omega) (by unfold Close enter2; omega)
  have c3 := signal7 (v:=exit2 n v Q)
    (y':=v+1+Q.sum+enter1 v Q+enter2 n v Q+exit2 n v Q)
    (p:=1) c2.2 (by unfold exit2 enter2 enter1; omega) (by unfold Close exit2; omega)
    (by unfold Close exit2; omega)
  have c4 := signal1 (v:=return2 n v Q)
    (y':=((v+1)::(Q++[enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q])).sum)
    (p:=(fibB (n-1)+fibB n+1)%2)
    c3.2 (by unfold return2 exit2 enter2 enter1; omega) (by unfold Close return2; omega)
    (by simp only [Close,List.sum_cons,sumCat,List.sum_nil,return2]; omega)
  refine ⟨.cons c1.1 (.cons c2.1 (.cons c3.1 (.cons c4.1 (.nil _)))),c4.2,?_⟩
  simp only [List.sum_cons,sumCat,List.sum_nil,return2]
  omega

end Bell295.Writer
