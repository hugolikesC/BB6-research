import warm.Scan295
import writer.Warm

/-!
The numerical check needs the exact sum but only a short prefix of the
writer's live queue. Each successful projected step extends to the real
Warm.tick with an arbitrary suffix. The exact outputs agree in order.
-/
namespace Bell295.WarmReader
open Writer
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

deriving instance DecidableEq for Cursor

structure Front where
  n : Nat
  x : Nat
  q : Nat
  entries : List Nat
  deriving DecidableEq

def Front.wire (f : Front) : Warm := ⟨f.n,f.x,f.q,f.entries,[],[]⟩
def clip (w : Warm) : Front := ⟨w.n,w.x,w.q,w.front⟩

def Front.Fits (f : Front) (w : Warm) :=
  w.n=f.n ∧ w.x=f.x ∧ w.q=f.q ∧ ∃ rest, w.front ++ w.back.reverse = f.entries ++ rest

theorem shadow {n x q : Nat} {f a b r R : List Nat} {u : Warm}
    (old : a ++ b.reverse = f ++ R)
    (h : Warm.tick ⟨n,x,q,f,[],[]⟩ = some u) :
    ∃ w, Warm.tick ⟨n,x,q,a,b,r⟩ = some w ∧ w.n=u.n ∧ w.x=u.x ∧ w.q=u.q ∧
      w.front ++ w.back.reverse = u.front ++ (R ++ u.rev.reverse) ∧
      w.rev.reverse = r.reverse ++ u.rev.reverse := by
  simp only [Warm.tick,List.reverse_nil,List.append_nil,old] at h ⊢
  split at h
  next up =>
    cases h
    rw [if_pos up]
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_⟩ <;>
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,← List.append_assoc,old]
  next up =>
    rw [if_neg up]
    split at h
    next pair =>
      cases h
      rw [if_pos pair]
      refine ⟨_,rfl,rfl,rfl,rfl,?_,?_⟩ <;>
        simp only [List.reverse_cons,List.reverse_nil,List.nil_append,← List.append_assoc,old]
    next pair =>
      rw [if_neg pair]
      cases f with
      | nil => contradiction
      | cons v remaining =>
        simp only [List.cons_append] at h ⊢
        split at h
        next take =>
          cases h
          rw [if_pos take]
          refine ⟨_,rfl,rfl,rfl,rfl,?_,?_⟩ <;>
            simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc]
        next take =>
          rw [if_neg take]
          split at h
          next test =>
            cases h
            rw [if_pos test]
            refine ⟨_,rfl,rfl,rfl,rfl,?_,?_⟩ <;>
              simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,
                List.cons_append]
          next test => contradiction

theorem Front.Fits.step {f : Front} {w u : Warm}
    (fit : f.Fits w) (h : f.wire.tick = some u) :
    ∃ w', w.tick = some w' ∧ (clip u).Fits w' ∧
      w'.rev.reverse = w.rev.reverse ++ u.rev.reverse := by
  rcases f with ⟨n,x,q,front⟩
  rcases w with ⟨n',x',q',a,b,r⟩
  change n'=n ∧ x'=x ∧ q'=q ∧ ∃ R, a ++ b.reverse = front ++ R at fit
  obtain ⟨rfl,rfl,rfl,R,old⟩ := fit
  obtain ⟨w',step,nn,xx,qq,queue,rev⟩ := shadow (r:=r) old h
  exact ⟨w',step,⟨nn,xx,qq,R ++ u.rev.reverse,queue⟩,rev⟩

def feed : List Nat → Cursor → Nat → Option (Cursor × Nat)
  | [],c,t => some (c,t)
  | v::vs,c,t => do
    let (c',t') ← c.tick t v
    feed vs c' t'

theorem feed_scan {L : List Nat} {c d : Cursor} {t j : Nat}
    (h : feed L c t = some (d,j)) : scan L c t = some (d.level,j) := by
  induction L generalizing c t with
  | nil => cases h; rfl
  | cons v vs ih =>
    rw [feed] at h
    rw [scan]
    cases step : c.tick t v with
    | none => rw [step] at h; contradiction
    | some p =>
      obtain ⟨u,w⟩ := p
      rw [step] at h
      exact ih (c:=u) (t:=w) h

theorem feed_append {L R : List Nat} {c u d : Cursor} {t w j : Nat}
    (h : feed L c t = some (u,w)) (k : feed R u w = some (d,j)) :
    feed (L ++ R) c t = some (d,j) := by
  induction L generalizing c t with
  | nil => cases h; exact k
  | cons v vs ih =>
    rw [feed] at h
    rw [List.cons_append,feed]
    cases step : c.tick t v with
    | none => rw [step] at h; contradiction
    | some p =>
      obtain ⟨a,b⟩ := p
      rw [step] at h
      exact ih (c:=a) (t:=b) h

structure Joint where
  writer : Front
  reader : Cursor
  wait : Nat
  count : Nat
  deriving DecidableEq

def Joint.tick (s : Joint) : Option Joint := do
  let u ← s.writer.wire.tick
  let (d,j) ← feed u.rev.reverse s.reader s.wait
  return ⟨clip u,d,j,s.count+u.rev.length⟩

def Joint.ValidAt (s : Joint) (k : Nat) :=
  ∃ w, warm k = some w ∧ s.writer.Fits w ∧ w.rev.length = s.count ∧
    feed ([4,12,26,49] ++ w.rev.reverse) start 1 = some (s.reader,s.wait)

theorem Joint.ValidAt.step {s t : Joint} {k : Nat} (ok : s.ValidAt k)
    (h : s.tick = some t) : t.ValidAt (k+1) := by
  obtain ⟨w,real,fit,len,reads⟩ := ok
  unfold Joint.tick at h
  cases hu : s.writer.wire.tick with
  | none => rw [hu] at h; contradiction
  | some u =>
    obtain ⟨w',step,fit',rev⟩ := fit.step hu
    cases hd : feed u.rev.reverse s.reader s.wait with
    | none => simp [hu,hd] at h
    | some p =>
      obtain ⟨d,j⟩ := p
      simp [hu,hd] at h
      cases h
      refine ⟨w',?_,fit',?_,?_⟩
      · rw [warm,real]
        exact step
      · have lengths := congrArg List.length rev
        simp only [List.length_append,List.length_reverse,len] at lengths
        exact lengths
      · rw [rev,←List.append_assoc]
        exact feed_append reads hd

def runJoint : Nat → Joint → Option Joint
  | 0, s => some s
  | k+1, s => s.tick.bind (runJoint k)

theorem run_ok {s t : Joint} {k len : Nat} (ok : s.ValidAt k)
    (h : runJoint len s = some t) : t.ValidAt (k+len) := by
  induction len generalizing s k with
  | zero => cases h; exact ok
  | succ len ih =>
    rw [runJoint] at h
    cases step : s.tick with
    | none => rw [step] at h; contradiction
    | some u =>
      rw [step] at h
      have f := ih (ok.step step) h
      rw [show k+1+len=k+len.succ by omega] at f
      exact f

end Bell295.WarmReader
