import Transfer295
import gscore.Weights

/-! Exact score at the word reached by the upper M2 branch. This counts
the entire tape after the final write-one transition into Z. -/
namespace Bell295.Scoring
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def leftWeight : BaseL → Nat
  | [] => 0
  | (_,k)::l => k+1+leftWeight l

def rightWeight : BaseR → Nat
  | [] => 0
  | .r2::r => 2+rightWeight r
  | .r3::r => 3+rightWeight r
  | .r1 _::r => 1+rightWeight r

theorem L_counts (L : BaseL) : Counts (Lword L) (leftWeight L) := by
  induction L with
  | nil => exact empty
  | cons a L ih =>
    obtain ⟨z,k⟩ := a
    simpa [Lword,leftWeight,wt] using ((ih.bit false).run true (k+1)).run false z

theorem R_counts (R : BaseR) : Counts (Rrest R) (rightWeight R) := by
  induction R with
  | nil => exact empty
  | cons x R ih =>
    cases x with
    | r2 => simpa [Rrest,rightWeight,wt,←Nat.add_assoc] using
        ((ih.bit false).bit true).bit true
    | r3 => simpa [Rrest,rightWeight,wt,←Nat.add_assoc] using
        (((ih.bit false).bit true).bit true).bit true
    | r1 z => simpa [Rrest,rightWeight,wt] using
        ((ih.bit false).bit true).run false z

theorem weightQ (x : Nat) (L : BaseL) :
    leftWeight (repQ x L) = 2*x+leftWeight L := by
  induction x with
  | zero => simp [repQ]
  | succ x ih => simp only [repQ,leftWeight,ih]; omega

theorem weightP (x : Nat) (R : BaseR) :
    rightWeight (repP x R) = 3*x+rightWeight R := by
  induction x with
  | zero => simp [repP]
  | succ x ih => simp only [repP,rightWeight,ih]; omega

theorem weightU (x : Nat) (R : BaseR) :
    rightWeight (repCons (.r1 3) x R) = x+rightWeight R := by
  induction x with
  | zero => simp [repCons]
  | succ x ih => simp only [repCons,rightWeight,ih]; omega

theorem weightRev (A : List Nat) (L : BaseL) :
    leftWeight (revL A L) = 2*A.sum + A.length + leftWeight L := by
  induction A generalizing L with
  | nil => simp [revL]
  | cons v A ih =>
    simp only [revL,ih,leftWeight,weightQ,List.sum_cons,List.length_cons]
    omega

theorem weightT : ∀ n, rightWeight (baseT n) = fibB (n+1) + n + n%2 + 2
  | 0 => rfl
  | 1 => rfl
  | k+2 => by
    have hz : fibB (k+2+1) = fibB (k+2)+fibB (k+1)+2 := rfl
    rw [baseT,weightU,rightWeight,rightWeight,weightT k,hz]
    omega

def finalConf (L : BaseL) (R : BaseR) : Conf :=
  ⟨.Z,false,push true (push true (push false (push true (Rword R)))),Lword L⟩

theorem final_score (L : BaseL) (R : BaseR) :
    Score (finalConf L R) (3+rightWeight R+leftWeight L) := by
  have c : Counts (Rword R) (rightWeight R) := by
    simpa [Rword,wt] using (R_counts R).bit false
  refine ⟨_,_,(((c.bit true).bit false).bit true).bit true,L_counts L,?_⟩
  simp only [finalConf,wt]
  omega

/-- q is the sum of the pre-gate queue and len includes the front. -/
def scoreFormula (n q len : Nat) : Nat :=
  16*q + len + fibB (n-1) + n + n%2 + 21 - 3*fibB n

def gateL (k v : Nat) (Q : List Nat) : BaseL :=
  repQ (v-fibB (k+4)+1 - fibB (k+4) - 1)
    (revL (twoList k v Q) ((2,0) :: repQ ((twoList k v Q).sum +
      (v-fibB (k+4)+1) - 2) []))

def gateR (k : Nat) : BaseR :=
  repP (2*fibB (k+4)) (.r2 :: .r1 2 :: repP 5 (.r3 :: tailTk_m3 k))

theorem gate_score (k v : Nat) (Q : List Nat) (lo : 2*fibB (k+4) ≤ v) :
    Score (finalConf (gateL k v Q) (gateR k))
      (scoreFormula (k+2) (v+Q.sum) (Q.length+1)) := by
  have he : fibB (k+4) = fibB (k+3) + fibB (k+2) + 2 := rfl
  have hb := fibB_ge_three (k+2) (by omega)
  have e : 3+rightWeight (gateR k) + leftWeight (gateL k v Q) =
      scoreFormula (k+2) (v+Q.sum) (Q.length+1) := by
    simp only [gateR,gateL,weightP,weightQ,weightRev,leftWeight,rightWeight,
      tailTk_m3,weightU,weightT,twoList,oneList,List.sum_cons,List.length_cons,
      List.length_reverse,revTotal,enter1,enter2,scoreFormula,
      (show k+2-1=k+1 by omega)]
    omega
  rw [← e]
  exact final_score _ _

theorem gate_scored (k v : Nat) (Q : List Nat) (hQ : AllPos Q.reverse)
    (lo : 2*fibB (k+4) ≤ v) :
    ∃ d n, 1 ≤ n ∧ ReachesIn tm n (baseEncode (sPoint (k+2) (Q.reverse ++ [v]) 1)) d
      ∧ d.q = .Z ∧ Score d (scoreFormula (k+2) (v+Q.sum) (Q.length+1)) := by
  have h := fibB_pos (k+4) (by omega)
  have h1 := to_second k v Q hQ (by omega)
  have h2 := bounce_M2_halt_gt k (twoList k v Q) (second_good k v Q hQ (by omega))
    (v-fibB (k+4)+1) (by omega)
  obtain ⟨n, hn, r⟩ := h1.trans h2
  have last : ReachesIn tm 2 (baseEncode (.sARA,(0,1)::gateL k v Q,gateR k))
      (finalConf (gateL k v Q) (gateR k)) := rfl
  exact ⟨_,n+2,by omega,r.trans last,rfl,gate_score k v Q lo⟩

theorem exact_score {s : Queue} {E : List Nat} (w : Writes seed E s) (g : Gate s) :
    ∃ t d, FirstHalt t ∧ ReachesIn tm t blank d ∧ d.q = .Z ∧
      Score d (scoreFormula s.n s.Q.sum s.Q.length) ∧
      14*s.Q.sum ≤ scoreFormula s.n s.Q.sum s.Q.length ∧
      scoreFormula s.n s.Q.sum s.Q.length ≤ t := by
  have vld := w.valid valid_seed
  obtain ⟨t,h⟩ := w.raw valid_seed
  rcases s with ⟨n,A,x⟩
  obtain ⟨v,Q,e,hn,lo⟩ := g
  change 3 ≤ n at hn
  change 2*fibB (n+2) ≤ v at lo
  change Queue.mk n A x = ⟨n,v::Q,1⟩ at e
  cases e
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  change 2*fibB (k+4) ≤ v at lo
  obtain ⟨_,_,_,_,pos⟩ := vld
  have p : AllPos Q.reverse :=
    revPositive Q (by intro z hz; exact pos z (List.mem_cons_of_mem _ hz))
  obtain ⟨d,m,_,r,hd,sc⟩ := gate_scored k v Q p lo
  simp only [queueEncode,queueBase,List.reverse_cons] at h
  have raw := seeded.trans (h.trans r)
  refine ⟨_,d,⟨⟨d,raw,hd⟩,raw.exact⟩,raw,hd,sc,?_,score_le_time raw sc⟩
  have he : fibB (k+4) = fibB (k+3) + fibB (k+2) + 2 := rfl
  simp only [scoreFormula,List.sum_cons,List.length_cons]
  omega

#print axioms exact_score
end Bell295.Scoring
