import Transfer295
import reader.Read295
import variants.Starts125
import variants.Starts135

/-! Bridge each alternate blank start through its literal startup, the
oldest-first queue and the first pending control point. The finite emission
and reader certificates after that point remain explicit premises. -/
namespace Bell295.Variants
open Packed
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private def zeros : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => add false (zeros k a)

private theorem zeroString (k a : Nat) : bits (zeros k a) = many false k (bits a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros, cell, ih]; rfl

private def packedRest : BaseR → Nat
  | [] => 0
  | .r2 :: r => add true (add true (add false (packedRest r)))
  | .r3 :: r => add true (add true (add true (add false (packedRest r))))
  | .r1 z :: r => zeros z (add true (add false (packedRest r)))

private theorem rest_ok (r : BaseR) : bits (packedRest r) = Rrest r := by
  induction r with
  | nil => exact empty
  | cons h r ih =>
    cases h <;> simp only [packedRest, Rrest, cell, zeroString, ih]

private theorem state_ok (r : BaseR) :
    decode ⟨.C,false,add false (packedRest r),0⟩ = baseEncode (.sARB,[],r) := by
  simp only [decode,baseEncode,Rword,Lword,cell,rest_ok,empty,push_blank]

def early125 : Queue := ⟨1,[4,12,26],8⟩
def seed125 : Queue := ⟨2,[4,12,26,49],6⟩
def seed135 : Queue := ⟨1,[3,6,12,28],5⟩

theorem seeded125_early : ReachesIn tm 52581 (startIn .C) (queueEncode early125) := by
  change ReachesIn tm 52581 (startIn .C) (baseEncode (.sARB, [],
    encBlocks [26,12,4] (repP 8 (.r1 3 :: baseT 1))))
  rw [←state_ok]
  exact startup125

theorem seeded125 : ∃ k, 52581 < k ∧
    ReachesIn tm k (startIn .C) (queueEncode seed125) := by
  obtain ⟨t,ht,run⟩ := up_raw 1 [26,12,4] 8 (by decide)
    (by simp [AllPos]) (by decide)
  exact ⟨52581+t,by omega,seeded125_early.trans run⟩

theorem seeded135 : ReachesIn tm 60454 (startIn .D) (queueEncode seed135) := by
  change ReachesIn tm 60454 (startIn .D) (baseEncode (.sARB, [],
    encBlocks [28,12,6,3] (repP 5 (.r1 3 :: baseT 1))))
  rw [←state_ok]
  exact startup135

theorem valid125 : Valid seed125 := by simp [Valid,seed125]
theorem valid135 : Valid seed135 := by simp [Valid,seed135]

theorem reader125 {E : List Nat} (read : ReadCert 4 1 ([4,12,26,49] ++ E)) :
    GhostHalt (extend seed125 E) := by
  refine .prev (.up 2 6 ([4,12,26,49] ++ E) (by decide) (by decide))
    (.prev (.pair 3 2 _ (by decide) (by decide) (by decide))
    (.prev (.pair 3 4 _ (by decide) (by decide) (by decide))
    (.prev (.pair 3 6 _ (by decide) (by decide) (by decide))
    (.prev (.up 3 8 _ (by decide) (by decide)) ?_))))
  exact read.sound (show Ready 4 1 by unfold Ready; decide)

theorem reader135 {E : List Nat} (read : ReadCert 4 2 ([3,6,12,28] ++ E)) :
    GhostHalt (extend seed135 E) := by
  refine .prev (.up 1 5 ([3,6,12,28] ++ E) (by decide) (by decide))
    (.prev (.pair 2 3 _ (by decide) (by decide) (by decide))
    (.prev (.up 2 5 _ (by decide) (by decide)) ?_))
  exact read.sound (show Ready 4 2 by unfold Ready; decide)

theorem join {p : State → State} {f : Tab} (matched : Match p f)
    {s q : Queue} {E : List Nat} {k : Nat}
    (init : ReachesIn tm k (startIn (p .A)) (queueEncode s))
    (valid : Valid s) (w : Writes s E q) (stop : GhostHalt (extend s E)) :
    ∃ n, k<n ∧ First f n := by
  obtain ⟨F,u,path,gate⟩ := w.transfer stop
  obtain ⟨t,h⟩ := path.raw valid
  obtain ⟨d,m,hm,r,hd⟩ := gate.raw (path.valid valid)
  exact ⟨k+(t+m),by omega,matched.pull (init.trans (h.trans r)) hd⟩

theorem from125 {E : List Nat} {s : Queue}
    (writer : Writes seed125 E s) (reader : ReadCert 4 1 ([4,12,26,49] ++ E)) :
    ∃ n, 52581<n ∧ First tab125 n := by
  obtain ⟨k,hk,h⟩ := seeded125
  obtain ⟨n,hn,hf⟩ := join matched125 h valid125 writer (reader125 reader)
  exact ⟨n,by omega,hf⟩

theorem from135 {E : List Nat} {s : Queue}
    (writer : Writes seed135 E s) (reader : ReadCert 4 2 ([3,6,12,28] ++ E)) :
    ∃ n, 60454<n ∧ First tab135 n :=
  join matched135 seeded135 valid135 writer (reader135 reader)

#print axioms from125
#print axioms from135
end Bell295.Variants
