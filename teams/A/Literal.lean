import Checkpoints

/- End-to-end statements with the printed machine IDs as inputs.
   An absolute invariant may inspect positions and the previous direction.
   Only its existential projections at the specified checkpoints are
   required to be semilinear. -/
namespace RawReview.Printed

open Ternary (Machine Label Cfg Halts Semi m446 m468 ReachesDiagonal)
open GapReview (Sections Included Sound Seen)

def stepID (s : String) (w : World) : Option World :=
  if w.q = .Z then some w else (readOp s w.q (scan w)).map (move w)

def runID (s : String) : Nat → World → Option World
  | 0, w => some w
  | n+1, w => (stepID s w).bind (runID s n)

def HaltAt (s : String) (w : World) (n : Nat) :=
  ∃ v, runID s n w = some v ∧ v.q = .Z
def Stops (s : String) (w : World) := ∃ n, HaltAt s w n

theorem one {s : String} {M : Table} (a : Matches s M) (w : World) :
    stepID s w = some (step M w) := by
  unfold stepID step
  by_cases z : w.q = .Z
  · rw [if_pos z, if_pos z]
  · rw [if_neg z, if_neg z, a.2.2 _ _ z]
    rfl

theorem trace {s : String} {M : Table} (a : Matches s M) (n : Nat) (w : World) :
    runID s n w = some (RawReview.run M n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [runID, one a, RawReview.run]
    exact ih _

theorem at_iff {s : String} {M : Table} (a : Matches s M) (w : World) (n : Nat) :
    HaltAt s w n ↔ (RawReview.run M n w).q = .Z := by
  unfold HaltAt
  rw [trace a]
  simp

theorem stop_iff {s : String} {M : Table} (a : Matches s M) (w : World) :
    Stops s w ↔ ∃ n, (RawReview.run M n w).q = .Z :=
  exists_congr (at_iff a w)

theorem line33 : Stops id33 blank ↔ ∃ n, Antihydra.credit n < 0 :=
  (stop_iff matches33 blank).trans start33

theorem first33 (n : Nat) (h : Antihydra.safe n) (f : Antihydra.credit (n+1) < 0) :
    HaltAt id33 blank (Antihydra.clock (n+1)) ∧
    ∀ t, t < Antihydra.clock (n+1) → ¬HaltAt id33 blank t := by
  obtain ⟨a,b⟩ := exact33 n h f
  exact ⟨(at_iff matches33 _ _).mpr a, fun t lt k => b t lt ((at_iff matches33 _ _).mp k)⟩

theorem line446 : Stops id446 blank ↔ ReachesDiagonal 1 9 :=
  (stop_iff matches446 blank).trans start446

theorem line468 : Stops id468 blank ↔ ReachesDiagonal 4 2 :=
  (stop_iff matches468 blank).trans start468

/- No assumption of translation invariance on S. A label is included if
   at least one actual world in S represents it, at any head position. -/
def project (cfg : Label → Cfg) (S : World → Prop) : Sections :=
  fun p x y => ∃ w, S w ∧ encodeT w = cfg (p,x,y)
def SafeSet (s : String) (S : World → Prop) := ∀ w, S w → ¬Stops s w
def Misses (s : String) (cfg : Label → Cfg) (S : World → Prop) :=
  ∃ t z w, runID s t blank = some w ∧ encodeT w = cfg z ∧ ¬Included (project cfg S) z

theorem sound {s : String} {M : Table} {m : Machine}
    (a : Matches s M) (h : ∀ w, encodeT (step M w) = Ternary.tick m (encodeT w))
    (cfg : Label → Cfg) {S : World → Prop} (safe : SafeSet s S) :
    Sound (project cfg S) m cfg := by
  intro z hz
  rcases z with ⟨p,x,y⟩
  obtain ⟨w,sw,ew⟩ := hz
  rintro ⟨n,bad⟩
  apply safe w sw
  apply (stop_iff a w).mpr
  exact ⟨n,by rw [stateT, runT _ _ h, ew]; exact bad⟩

theorem omitted {s : String} {M : Table} {cfg : Label → Cfg} {S : World → Prop}
    (a : Matches s M)
    (r : ∃ t z, Seen M cfg t z ∧ ¬Included (project cfg S) z) :
    Misses s cfg S := by
  obtain ⟨t,z,e,k⟩ := r
  exact ⟨t,z,RawReview.run M t blank,trace a t blank,e,k⟩

theorem outside446 (S : World → Prop)
    (sem : ∀ p, Semi (project Ternary.Line446.cfg S p)) (safe : SafeSet id446 S) :
    Misses id446 Ternary.Line446.cfg S :=
  omitted matches446
    (GapReview.miss446 _ sem (sound matches446 (m:=m446) step446 _ safe))

theorem outside468 (S : World → Prop)
    (sem : ∀ p, Semi (project Ternary.Line468.cfg S p)) (safe : SafeSet id468 S) :
    Misses id468 Ternary.Line468.cfg S :=
  omitted matches468
    (GapReview.miss468 _ sem (sound matches468 (m:=m468) step468 _ safe))

/- Local proof obligations only. A reader need not assume that any state
   is safe, or know whether either blank run halts. -/
structure Invariant (s : String) (S : World → Prop) : Prop where
  start : S blank
  live : ∀ w, S w → w.q ≠ .Z
  closed : ∀ w v, S w → stepID s w = some v → S v

theorem Invariant.reach {s : String} {S : World → Prop} (h : Invariant s S)
    {n : Nat} {w v : World} (a : S w) (r : runID s n w = some v) : S v := by
  induction n generalizing w with
  | zero =>
    have eq : w = v := Option.some.inj r
    exact eq ▸ a
  | succ n ih =>
    rw [runID] at r
    cases stepEq : stepID s w with
    | none => simp [stepEq] at r
    | some u =>
      rw [stepEq] at r
      exact ih (h.closed w u a stepEq) r

theorem Invariant.safe {s : String} {S : World → Prop} (h : Invariant s S) :
    SafeSet s S := by
  rintro w a ⟨n,v,r,z⟩
  exact h.live v (h.reach a r) z

theorem Invariant.covers {s : String} {S : World → Prop} (h : Invariant s S)
    (cfg : Label → Cfg) : ¬Misses s cfg S := by
  rintro ⟨t,⟨p,x,y⟩,w,r,e,k⟩
  exact k ⟨w,h.reach h.start r,e⟩

theorem noInvariant446 (S : World → Prop)
    (sem : ∀ p, Semi (project Ternary.Line446.cfg S p)) :
    ¬Invariant id446 S :=
  fun h => h.covers _ (outside446 S sem h.safe)

theorem noInvariant468 (S : World → Prop)
    (sem : ∀ p, Semi (project Ternary.Line468.cfg S p)) :
    ¬Invariant id468 S :=
  fun h => h.covers _ (outside468 S sem h.safe)

#print axioms trace
#print axioms line33
#print axioms first33
#print axioms line446
#print axioms line468
#print axioms outside446
#print axioms outside468
#print axioms noInvariant446
#print axioms noInvariant468
end RawReview.Printed
