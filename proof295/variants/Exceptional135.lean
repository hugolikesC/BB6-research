import variants.Extras135

/-!
Extra integer strips for the oldest-first read, proved on the literal
machine. The lists in these lemmas use reversed order, matching sPoint.
Back requires all new emissions to be positive and behind the indicated
old entries. Every successful return has at least one emitted cell.
-/
namespace Bell295.Variants.More
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192

def Back (k : Nat) (input : BaseState) (old : List Nat) (x : Nat) :=
  ∃ E : List Nat, 1 ≤ E.length ∧ AllPos E ∧
    BR 1 input (sPoint (k+2) (E ++ old) x)

def Stops (input : BaseState) :=
  ∃ d n, 1 ≤ n ∧ ReachesIn tm n (baseEncode input) d ∧ d.q = .Z

private theorem stopAt {s : BaseState} {L : BaseL} {R : BaseR}
    (h : BR 1 s (.sARA,(0,1)::L,R)) : Stops s := by
  obtain ⟨n,_,run⟩ := h
  obtain ⟨d,r,z⟩ := final_two L R
  exact ⟨d,n+2,by omega,run.trans r,z⟩

private theorem four (k : Nat) {input : BaseState} (E old : List Nat)
    (he : AllPos E) (ho : AllPos old)
    (t : BR 1 input (sPoint (k+1) (E ++ old) (fibB (k+1)+5))) :
    Back k input old 4 := by
  have u := up_raw (k+1) (E ++ old) (fibB (k+1)+5) (by omega)
    (allPos_append he ho) (by omega)
  rw [show fibB (k+1)+5-fibB (k+1)-1 = 4 by omega] at u
  let j := (E ++ old).sum + (fibB (k+1)+5) - 1
  exact ⟨j::E,by simp,⟨by unfold j; omega,he⟩,(t.trans u).mono (by omega)⟩

private theorem atOne (k v : Nat) (A : List Nat) (hA : AllPos A)
    (hv : fibB (k+2)+1 ≤ v) :
    BR 1 (sPoint (k+2) (A ++ [v]) 1)
      (turning ((A.sum+v)::A) (v-fibB (k+2)) (tailM1_m1 k)) := by
  have h1 := sweep_one (A ++ [v]) (k+2)
  have h2 := bounce_S_x1_gt k A hA v hv
  have h3 := sweep ((A.sum+v)::A) (v-fibB (k+2)) (by omega) (tailM1_m1 k)
  exact (h1.trans (h2.trans h3)).mono (by omega)

private theorem atTwo (k v : Nat) (A : List Nat) (hA : AllPos A)
    (hv : fibB (k+4) ≤ v) :
    let B := (A.sum+v)::A
    BR 1 (sPoint (k+2) (A ++ [v]) 1)
      (turning ((B.sum+(v-fibB (k+2))-1)::B) (v-fibB (k+4)+1) (tailM2_m1 k)) := by
  let B := (A.sum+v)::A
  have f : fibB (k+4) = fibB (k+3)+fibB (k+2)+2 := rfl
  have h1 := atOne k v A hA (by omega)
  have h2 := bounce_M1_gt k B ⟨by omega,hA⟩ (v-fibB (k+2)) (by omega)
  rw [show v-fibB (k+2)-fibB (k+3)-1=v-fibB (k+4)+1 by omega] at h2
  have h3 := sweep_m2 k ((B.sum+(v-fibB (k+2))-1)::B)
    (v-fibB (k+4)+1) (by omega)
  exact (h1.trans (h2.trans h3)).mono (by omega)

theorem mergeB (k w : Nat) (A : List Nat) (hA : AllPos A) (hw : 1 ≤ w) :
    Back k (sPoint (k+2) ((A ++ [w]) ++ [fibB (k+2)]) 1)
      (A ++ [w+fibB (k+2)+1]) 2 := by
  let a := (A ++ [w]).sum + 2*fibB (k+2)+1
  let y := w+fibB (k+2)+1
  have h1 := sweep_one ((A ++ [w]) ++ [fibB (k+2)]) (k+2)
  have h2 := bounce_S_x1_eq_cons k A hA w hw
  have h3 := sweep_z (a::A) y
    (repCons (.r1 3) (fibB (k+1)+2) (.r1 2 :: .r3 :: baseT (k+1)))
  have h4 := bounce_M1Z_cons k a A hA y (by unfold y; omega)
  exact ⟨[a+fibB (k+1)+3],by simp,⟨by omega,trivial⟩,
    (h1.trans (h2.trans (h3.trans h4))).mono (by omega)⟩

theorem mergeZM (k w : Nat) (A : List Nat) (hA : AllPos A) (hw : 1 ≤ w) :
    Back k (sPoint (k+2) ((A ++ [w]) ++ [fibB (k+4)-1]) 1)
      (A ++ [w+fibB (k+4)]) 4 := by
  let v := fibB (k+4)-1
  let g := (A ++ [w]).sum + v
  let B := g::A
  let a := (B ++ [w]).sum + fibB (k+4) + fibB (k+3)
  let y := w+fibB (k+4)
  have f : fibB (k+4) = fibB (k+3)+fibB (k+2)+2 := rfl
  have hg : 1 ≤ g := by unfold g v; omega
  have hb : AllPos B := ⟨hg,hA⟩
  have hy : 1 ≤ y := by unfold y; omega
  have h1 := atOne k v (A ++ [w]) (allPos_append hA ⟨hw,trivial⟩)
    (by unfold v; omega)
  unfold turning at h1
  rw [show v-fibB (k+2)-1 = fibB (k+3) by unfold v; omega] at h1
  have h2 := bounce_M1_eq_cons k B hb w hw
  have h3 := sweep_z (a::B) y (.r1 3 :: .r1 2 :: .r3 :: baseT (k+2))
  have h4 := bounce_M2Z_cons k a B hb y hy
  refine four k [2*a+B.sum+y+fibB (k+2)+1,g] (A ++ [y])
    ⟨by omega,hg,trivial⟩ (allPos_append hA ⟨hy,trivial⟩) ?_
  exact (h1.trans (h2.trans (h3.trans h4))).mono (by omega)

theorem haltZ (k w : Nat) (A : List Nat) (hA : AllPos A) (hw : fibB (k+4) ≤ w) :
    Stops (sPoint (k+2) ((A ++ [w]) ++ [fibB (k+4)]) 1) := by
  let v := fibB (k+4)
  let g := (A ++ [w]).sum+v
  let h := (g::(A ++ [w])).sum+(v-fibB (k+2))-1
  have f : fibB (k+4) = fibB (k+3)+fibB (k+2)+2 := rfl
  have t := atTwo k v (A ++ [w]) (allPos_append hA ⟨by omega,trivial⟩) (by omega)
  dsimp only at t
  unfold turning at t
  rw [show v-fibB (k+4)+1-1=0 by unfold v; omega,encStream_append] at t
  have u := bounce_M2_halt_x1 k (h::g::A)
    ⟨by unfold h v; omega,by unfold g v; omega,hA⟩ w hw
  exact stopAt ((t.trans u).mono (by omega))

theorem restore2Z (k : Nat) (A : List Nat) (hA : AllPos A) :
    Back k (sPoint (k+2) (A ++ [2*fibB (k+4)-1]) 1)
      (A ++ [2*fibB (k+4)]) 4 := by
  let z := fibB (k+4)
  let v := 2*z-1
  let g := A.sum+v
  let h := (g::A).sum+(v-fibB (k+2))-1
  let B := h::g::A
  have f : z = fibB (k+3)+fibB (k+2)+2 := rfl
  have hz : 3 ≤ z := fibB_ge_three (k+4) (by omega)
  have hg : 1 ≤ g := by unfold g v; omega
  have hh : 1 ≤ h := by unfold h v; omega
  have t := atTwo k v A hA (show z ≤ v by unfold v; omega)
  dsimp only at t
  unfold turning at t
  rw [show v-fibB (k+4)+1-1 = z-1 by change v-z+1-1=z-1; unfold v; omega] at t
  have u := bounce_M2_eq k B ⟨hh,hg,hA⟩
  refine four k [4*B.sum+4*z+fibB (k+2)-8,2*B.sum+z-3,B.sum+z-2,h,g]
    (A ++ [2*z]) ⟨by omega,by simp only [B,List.sum_cons]; omega,by omega,hh,hg,trivial⟩
    (allPos_append hA ⟨by omega,trivial⟩) ?_
  exact (t.trans u).mono (by omega)

private def oneE (k w : Nat) (A : List Nat) := (A ++ [w]).sum + (fibB (k+2)+1)

private theorem oneZero (k w : Nat) (A : List Nat) (hA : AllPos A) (hw : 1 ≤ w) :
    BR 1 (sPoint (k+2) ((A ++ [w]) ++ [fibB (k+2)+1]) 1)
      (.sARA,[],.r1 2 :: encStream ((oneE k w A :: A) ++ [w])
        (.r1 2 :: .r3 :: tailM1_m1 k)) := by
  have t := atOne k (fibB (k+2)+1) (A ++ [w])
    (allPos_append hA ⟨hw,trivial⟩) (by omega)
  unfold turning at t
  rw [show fibB (k+2)+1-fibB (k+2)-1=0 by omega,encStream_append] at t
  exact t

theorem shiftLow (k w : Nat) (A : List Nat) (hA : AllPos A) (hw : 1 ≤ w)
    (lo : w < fibB (k+3)) :
    Back k (sPoint (k+2) ((A ++ [w]) ++ [fibB (k+2)+1]) 1)
      (A ++ [w+1,fibB (k+2)+1]) 2 := by
  let g := oneE k w A
  have hg : 1 ≤ g := by unfold g oneE; omega
  have t := oneZero k w A hA hw
  have u := bounce_M1_x1_lt k (g::A) ⟨hg,hA⟩ w hw (by omega)
  have h3 := fibB_ge_three (k+3) (by omega)
  exact ⟨[3*(g::A).sum+fibB (k+3)+w-2,g],by simp,⟨by omega,hg,trivial⟩,
    (t.trans u).mono (by omega)⟩

private def m3List (k w : Nat) (A : List Nat) :=
  let g := oneE k w A
  ((g::A).sum+w)::g::A

private theorem m3pos (k w : Nat) (A : List Nat) (hA : AllPos A) (hw : 1 ≤ w) :
    AllPos (m3List k w A) :=
  ⟨by omega, by unfold oneE; omega,hA⟩

private theorem atThree (k w : Nat) (A : List Nat) (hA : AllPos A)
    (hw : fibB (k+3)+2 ≤ w) :
    BR 1 (sPoint (k+2) ((A ++ [w]) ++ [fibB (k+2)+1]) 1)
      (turning (m3List k w A) (w-fibB (k+3)) (tailM3_m1 k)) := by
  let g := oneE k w A
  have hg : 1 ≤ g := by unfold g oneE; omega
  have t := oneZero k w A hA (by omega)
  have u := bounce_M1_x1_gt k (g::A) ⟨hg,hA⟩ w (by omega)
  have v := sweep (m3List k w A) (w-fibB (k+3)) (by omega) (tailM3_m1 k)
  exact (t.trans (u.trans v)).mono (by omega)

theorem haltShift (k w : Nat) (A : List Nat) (hA : AllPos A)
    (hw : fibB (k+3)+fibB (k+4)<w) :
    Stops (sPoint (k+2) ((A ++ [w]) ++ [fibB (k+2)+1]) 1) := by
  have hf := fibB_pos (k+4) (by omega)
  have t := atThree k w A hA (by omega)
  have u := bounce_M3_halt_gt k (m3List k w A) (m3pos k w A hA (by omega))
    (w-fibB (k+3)) (by omega)
  exact stopAt ((t.trans u).mono (by omega))

theorem shiftHigh (k w : Nat) (A : List Nat) (hA : AllPos A)
    (lo : fibB (k+3)+2 ≤ w) (hi : w < fibB (k+3)+fibB (k+4)) :
    Back k (sPoint (k+2) ((A ++ [w]) ++ [fibB (k+2)+1]) 1)
      (A ++ [w+1,fibB (k+2)+1]) 4 := by
  let g := oneE k w A
  have hg : 1 ≤ g := by unfold g oneE; omega
  have t := atThree k w A hA lo
  have u := bounce_M3_mid k (m3List k w A) (m3pos k w A hA (by omega))
    (w-fibB (k+3)) (by omega) (by omega)
  rw [show fibB (k+3)+1+(w-fibB (k+3))=w+1 by omega] at u
  have z := fibB_ge_three (k+4) (by omega)
  refine four k [7*(m3List k w A).sum + 3*fibB (k+4) + fibB (k+2) +
      3*(w-fibB (k+3))-9,(g::A).sum+w,g] (A ++ [w+1,fibB (k+2)+1])
    ⟨by omega,by omega,hg,trivial⟩ (allPos_append hA ⟨by omega,by omega,trivial⟩) ?_
  exact (t.trans u).mono (by omega)

#print axioms mergeB
#print axioms mergeZM
#print axioms haltZ
#print axioms restore2Z
#print axioms shiftLow
#print axioms shiftHigh
#print axioms haltShift
end Bell295.Variants.More
