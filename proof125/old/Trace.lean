import warm.Wire295
import writer.Definitions

/-! Prove the exact unconsumed prefix. The retained nine-item front is small.
The remainder grows only by appends. After the first 8,615 values have
been produced, the verifier can forget every subsequent appended value. -/
namespace Check125.WarmTrace
open Bell295 Bell295.Writer Bell295.WarmReader
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 16384

def Related (k : Nat) (f : Front) (a : List Nat) : Prop :=
  ∃ w, warm k = some w ∧ w.n=f.n ∧ w.x=f.x ∧ w.q=f.q ∧
       w.front ++ w.back.reverse = f.entries ++ a

def initialFront : Front := ⟨3,6,12127,[4,12,26,49,96,566,760,4546,6068]⟩
theorem initial : Related 3 initialFront [] := by
  exact ⟨(warm 3).getD Warm.start,rfl,rfl,rfl,rfl,rfl⟩

theorem Related.next {k : Nat} {f : Front} {a : List Nat} {u : Warm}
    (pre : Related k f a) (ok : f.wire.tick = some u) :
    Related (k+1) (clip u) (a ++ u.rev.reverse) := by
  rcases pre with ⟨⟨n,x,q,p,b,r⟩,h,hn,hx,hq,old⟩
  rcases f with ⟨n',x',q',v⟩
  change n=n' at hn
  change x=x' at hx
  change q=q' at hq
  subst n'
  subst x'
  subst q'
  change p ++ b.reverse = v ++ a at old
  obtain ⟨w,st,ne,xe,qe,eq,_⟩ := shadow (r:=r) old ok
  refine ⟨w,?_,ne,xe,qe,eq⟩
  rw [warm,h]
  exact st

def run : Nat → Front → Option (Front × List Nat)
| 0,f => some (f,[])
| k+1,f => match f.wire.tick with
  | none => none
  | some u => match run k (clip u) with
    | none => none
    | some (g,b) => some (g,u.rev.reverse ++ b)

def Trace (f g : Front) (k : Nat) (b : List Nat) : Prop :=
  ∀ {j : Nat} {a : List Nat}, Related j f a → Related (j+k) g (a++b)

theorem trace {f g : Front} (k : Nat) {b : List Nat} (h : run k f = some (g,b)) :
    Trace f g k b := by
  induction k generalizing f g b with
  | zero =>
    cases h
    intro j a pre
    simpa using pre
  | succ k ih =>
    rw [run] at h
    split at h
    · contradiction
    next u st =>
      split at h
      · contradiction
      next v c rest =>
        cases h
        intro j a pre
        rw [← List.append_assoc,show j+(k+1) = j+1+k by omega]
        exact ih rest (pre.next st)

theorem Trace.trans {f g h : Front} {k l : Nat} {a b : List Nat}
    (p : Trace f g k a) (q : Trace g h l b) : Trace f h (k+l) (a++b) := by
  intro j u pre
  rw [← Nat.add_assoc,← List.append_assoc]
  exact q (p pre)

def Tail (f g : Front) (k : Nat) := ∃ b, Trace f g k b

theorem only_front {f g : Front} (k : Nat) (h : (run k f).map Prod.fst = some g) :
    Tail f g k := by
  cases e : run k f with
  | none => rw [e] at h; contradiction
  | some u =>
    obtain ⟨w,b⟩ := u
    rw [e] at h
    cases h
    exact ⟨b,trace k e⟩

theorem Tail.trans {f g h : Front} {k l : Nat}
    (p : Tail f g k) (q : Tail g h l) : Tail f h (k+l) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  exact ⟨a++b,ha.trans hb⟩

theorem old_front {g h : Front} {b : List Nat}
    (p : Trace initialFront g 4317 b) (q : Tail g h 5932)
    (e : h.entries = [6068]) :
    ∃ tail, anchor.cfg.Q = 6068 :: (b ++ tail) := by
  obtain ⟨t,ht⟩ := q
  obtain ⟨w,he,_,_,_,hc⟩ := (p.trans ht) initial
  change warm 10252 = some w at he
  unfold anchor
  rw [he]
  simp only [e,List.nil_append,List.cons_append] at hc
  exact ⟨t,hc⟩

#print axioms old_front
end Check125.WarmTrace
