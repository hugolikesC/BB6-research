import score.Cut125
import gscore.Trace
import warm.Reader295

/-!
Endpoint-sensitive replay and direct reading, adapted from the proofs
in teams/G/gscore/Walk.lean and Read.lean. The first validated point on
this orbit has the four-item seed at (4,1). Its direct interval ends at
(48586,1) and its comparison lemma applies from level 48000 onward.
-/
namespace Check295.Scale125
open Bell295 Bell295.Writer
set_option autoImplicit false

inductive Follows : Cursor → List Mark → Cursor → Prop
| nil (s : Cursor) : Follows s [] s
| read {s t : Cursor} {m : Mark} {ms : List Mark}
    (bits : 1 ≤ m.bits ∧ m.bits ≤ 3) (safe : ¬hit m.bits s.t s.y)
    (tail : Follows (tick m.bits m.odd s) ms t) :
    Follows s (m::ms) t

theorem followPairs (u n : Nat) (s : Cursor) {rest : List Mark} {t : Cursor}
    (h : Follows (walk u n s) rest t) : Follows s (pairMarks u n ++ rest) t := by
  induction n generalizing s with
  | zero => exact h
  | succ k ih =>
    rw [walk] at h
    have a := ih _ h
    simp only [pairMarks,List.cons_append]
    exact .read (by change 1 ≤ 2 ∧ 2 ≤ 3; decide) (fun q => (by decide : ¬ 2=3) q.1)
      (.read (by change 1 ≤ 1 ∧ 1 ≤ 3; decide) (fun q => (by decide : ¬ 1=3) q.1) a)

def Finishes : Result → List Mark → Cursor → Prop
| .more c, ms, t => Follows c ms t
| _, _, _ => False

theorem step (g : CompleteWindows) (b : Batch) (r : Result) (rest : List Mark)
    {t : Cursor} (h : Finishes (nextResult b r) rest t) :
    Finishes r (b.marks ++ rest) t := by
  cases r with
  | reached => exact False.elim h
  | error => exact False.elim h
  | more s =>
    cases b with
    | one k u =>
      simp only [nextResult,consume] at h
      split at h
      next valid =>
        split at h
        next stop => exact False.elim h
        next safe => exact Follows.read (s:=s) (m:=⟨k,u⟩) (ms:=rest) valid safe h
      · exact False.elim h
    | pairs n u =>
      simp only [nextResult,consume] at h
      split at h
      · exact False.elim h
      next c ok =>
        change Follows c rest t at h
        rw [fast_correct g _ _ _ _ _ ok] at h
        exact followPairs u n s h

theorem replay_more (g : CompleteWindows) {bs : List Batch} {r : Result} {t : Cursor}
    (h : replay bs r = .more t) : Finishes r (expand bs) t := by
  induction bs generalizing r with
  | nil =>
    change r = .more t at h
    subst r
    exact Follows.nil _
  | cons b bs ih => exact step g b r _ (ih h)

theorem split_matches {q mg e f : Nat} {ms ns : List Mark} {vs : List Nat}
    (h : Matches q mg e (ms ++ ns) vs f) :
    ∃ xs ys z, vs = xs ++ ys ∧ Matches q mg e ms xs z ∧ Matches q mg z ns ys f := by
  induction ms generalizing e vs with
  | nil => exact ⟨[],vs,e,rfl,.nil _,h⟩
  | cons m ms ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ _ v _ _ c h =>
      obtain ⟨xs,ys,z,hvs,hx,hy⟩ := ih h
      exact ⟨v::xs,ys,z,by rw [hvs,List.cons_append],.cons c hx,hy⟩

end Check295.Scale125

namespace Bell295.AtGate125
open Bell295.AtGate
open Bell295.WarmReader
set_option autoImplicit false

theorem warm_step {s u : Cursor} {t v w : Nat} (g : s.Good)
    (check : s.tick t v = some (u,w)) :
    u.Good ∧ Reads s.level t [v] u.level w := by
  simp only [Cursor.tick] at check
  split at check
  next ok =>
    obtain ⟨safe, bracket⟩ := Bool.and_eq_true _ _ |>.mp ok
    cases check
    let q := s.probe (s.high + v + t)
    have hq : q.Good := g.probe _
    have cross : Cross s.level t v q.level := by
      have h := of_decide_eq_true bracket
      change s.level < q.level ∧ q.low ≤ s.high + v + t ∧ s.high + v + t < q.high at h
      rw [hq.low,hq.high,g.high] at h
      exact h
    refine ⟨hq.advance _,.read (g.safe safe) cross ?_⟩
    have hw : delay q.level (((s.high - t)%2 + v)%2) = waitFor s.level t v q.level := by
      rw [g.high]; rfl
    rw [Cursor.advance_level]
    change Reads _ _ [] (q.level + delay q.level (((s.high-t)%2 + v)%2))
      (delay q.level (((s.high-t)%2 + v)%2))
    rw [hw]
    exact .nil _ _
  · contradiction

theorem scan_reads {L : List Nat} {s : Cursor} {t n d : Nat} (g : s.Good)
    (h : scan L s t = some (n,d)) : Reads s.level t L n d := by
  induction L generalizing s t with
  | nil => cases h; exact .nil _ _
  | cons v vs ih =>
    rw [scan] at h
    cases step : s.tick t v with
    | none => rw [step] at h; contradiction
    | some z =>
      rcases z with ⟨u,w⟩
      rw [step] at h
      obtain ⟨gu,f⟩ := warm_step g step
      exact f.append (ih gu h)

theorem warm_reads : Reads 4 1 (Writer.seed125.Q ++ Writer.warmOutputs) 48586 1 :=
  scan_reads start_ok warm_scan

end Bell295.AtGate125

namespace Check295.Scale125
open Bell295 Bell295.Writer Bell295.AtGate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem lift_safe {ms : List Mark} {vs : List Nat} {e f margin : Nat} {z : Cursor}
    (cmp : Comparison) (mg : margin ≤ H) (matchers : Matches q margin e ms vs f)
    (n t : Nat) (ready : Ready n t) (lo : 48000 ≤ n)
    (bound : n+7*ms.length+100 ≤ H) (nonneg : (t:Int)*M ≤ phase n e)
    (passes : Follows (cursor n t e) ms z) :
    ∃ a b, Reads n t vs a b ∧ cursor a b f = z ∧ Ready a b ∧
      48000 ≤ a ∧ a+100 ≤ H ∧ (b:Int)*M ≤ phase a f := by
  induction matchers generalizing n t with
  | nil =>
    cases passes
    exact ⟨n,t,.nil n t,rfl,ready,lo,by simpa using bound,nonneg⟩
  | @cons e f m v ms vs cover _ ih =>
    have short := ready.2.1
    rw [List.length_cons] at bound
    cases passes with
    | read bits safe tail =>
      obtain ⟨⟨_,hi⟩,phaseLo,cross,_,ok⟩ :=
        cmp lo (by omega) short bits mg cover nonneg
      have ready' := (next_ready ready cross).1
      have short' := ready'.2.1
      rw [tick_eq ready cover.1 cross] at tail
      obtain ⟨a,b,r,rest⟩ := ih _ _ ready' (by omega) (by omega) (phase_bound _ phaseLo) tail
      exact ⟨a,b,.read (ok safe) cross r,rest⟩

/-- Once the weight of the prefix is known, the phase records the exact
level, despite the first field of the cursor being just a residue. -/
theorem cursor_inj {a b n t e : Nat} (h : cursor a b e = cursor n t e) :
    a = n ∧ b = t := by
  have h₁ : phase a e = phase n e := congrArg Cursor.y h
  have h₂ : b = t := congrArg Cursor.t h
  unfold phase at h₁
  have pos : 0 < M := by decide +kernel
  have ab : (a:Int)*M = (n:Int)*M := by omega
  refine ⟨?_,h₂⟩
  by_cases le : (a:Int) < n
  · have := Int.mul_lt_mul_of_pos_right le pos
    omega
  by_cases ge : (n:Int) < a
  · have := Int.mul_lt_mul_of_pos_right ge pos
    omega
  omega

theorem last_read {ms : List Mark} {vs : List Nat} {e margin v n : Nat}
    (cmp : Comparison) (mg : margin ≤ H)
    (matchers : Matches q margin 0 ms vs e)
    (bound : 48586+7*ms.length+100 ≤ H)
    (follow : Follows start ms (cursor n 1 e))
    (cover : Covers q margin e ⟨3,1⟩ v) (bad : hit 3 1 (phase n e)) :
    Reads 48586 1 vs n 1 ∧ 3 ≤ n ∧ 2*fibB (n+2) ≤ v := by
  obtain ⟨a,b,trace,eq,_,lo,hi,phaseLo⟩ :=
    lift_safe cmp mg matchers 48586 1 start_ready (by decide) bound (by decide +kernel) follow
  obtain ⟨ha,hb⟩ := cursor_inj eq
  subst a
  subst b
  have g := (cmp (t:=1) (m:=⟨3,1⟩) lo hi (by decide) (by decide) mg cover phaseLo).2.2.2.1 bad
  rw [show n-1+1=n by omega] at g
  exact ⟨trace,by omega,g⟩

#print axioms last_read
end Check295.Scale125

namespace Bell295.AtGate125
open Bell295.AtGate Bell295.Writer
set_option autoImplicit false

/-- Five erased-output rows establish the first pending read. The
producer's continuation is carried into the live queue unchanged. -/
theorem reach {n v : Nat} {L R E : List Nat} {s : Queue}
    (writer : Writes seed125 E s) (history : seed125.Q ++ E = L ++ (v::R))
    (reads : Reads 4 1 L n 1) (hn : 3 ≤ n) (big : 2*fibB (n+2) ≤ v) :
    ∃ F, Writes seed125 (E ++ F) ⟨n,v::(R ++ F),1⟩ ∧ Gate ⟨n,v::(R ++ F),1⟩ := by
  let goal : Queue := ⟨n,v::R,1⟩
  have terminal : ToGate goal (pending n 1 (v::R)) := by
    rw [pending,if_neg (by decide : ¬1=0),show n-1+1=n by omega]
    exact .stop ⟨v,R,rfl,hn,big⟩
  have from_seed : ToGate goal (extend seed125 E) := by
    change ToGate goal ⟨2,seed125.Q ++ E,6⟩
    rw [history]
    refine .prev (.up 2 6 _ (by decide) (by decide))
      (.prev (.pair 3 2 _ (by decide) (by decide) (by decide))
      (.prev (.pair 3 4 _ (by decide) (by decide) (by decide))
      (.prev (.pair 3 6 _ (by decide) (by decide) (by decide))
      (.prev (.up 3 8 _ (by decide) (by decide)) ?_))))
    exact reads.sound (show Ready 4 1 by unfold Ready; decide) terminal
  exact transfer writer from_seed

end Bell295.AtGate125

namespace Check295.Scale125
open Bell295 Bell295.Writer Bell295.AtGate
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 50000
set_option exponentiation.threshold 30000

theorem prefix_length {q mg e f : Nat} {ms : List Mark} {vs : List Nat}
    (h : Matches q mg e ms vs f) : vs.length = ms.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem matched_cut {a : List Batch} {vs : List Nat} {f : Nat}
    (m : Matches q margin 0 (expand (a ++ finalTwo)) vs f)
    (bits : sumBits (expand a) = hitExponent) :
    ∃ past v R, vs = past ++ (v::R) ∧ Matches q margin 0 (expand a) past hitExponent ∧
      Covers q margin hitExponent ⟨3,1⟩ v := by
  rw [expand_append] at m
  obtain ⟨past,tail,e,eq,hs,ht⟩ := split_matches m
  have idx := matches_bits hs
  rw [Nat.zero_add,bits] at idx
  subst e
  change Matches q margin hitExponent [⟨3,1⟩,⟨1,1⟩] tail f at ht
  cases ht with
  | cons cover _ => exact ⟨past,_,_,eq,hs,cover⟩

theorem queue_at_hit {a : List Batch} {vs : List Nat} {s : Queue} {f : Nat}
    (cmp : Comparison) (windows : CompleteWindows)
    (written : Writes seed125 (warmOutputs ++ vs) s)
    (m : Matches q margin 0 (expand (a ++ finalTwo)) vs f)
    (len : (expand a).length + 2 = hitCount) (bits : sumBits (expand a) = hitExponent)
    (checked : replay a (.more start) = .more (cursor hitLevel 1 hitExponent)) :
    ∃ E z past, Writes seed125 E z ∧ Gate z ∧
      seed125.Q ++ E = (seed125.Q ++ warmOutputs ++ past) ++ z.Q ∧
      z.n = hitLevel ∧ past.length+2 = hitCount ∧
      Matches q margin 0 (expand a) past hitExponent := by
  obtain ⟨past,v,R,eq,hs,cover⟩ := matched_cut m bits
  have bound : 48586 + 7*(expand a).length + 100 ≤ H := by
    have total := count_bound
    omega
  have follow : Follows start (expand a) (cursor hitLevel 1 hitExponent) :=
    replay_more windows checked
  obtain ⟨read,hn,hv⟩ := last_read cmp margin_bound hs bound follow cover cursor_hits
  have hist : seed125.Q ++ (warmOutputs ++ vs) =
      (seed125.Q ++ warmOutputs ++ past) ++ (v::R) := by
    rw [eq]
    simp only [List.append_assoc]
  obtain ⟨F,path,gate⟩ :=
    AtGate125.reach written hist (AtGate125.warm_reads.append read) hn hv
  refine ⟨_,_,past,path,gate,?_,rfl,?_,hs⟩
  · rw [← List.append_assoc,hist,List.append_assoc,List.cons_append]
  · rw [prefix_length hs,len]

#print axioms queue_at_hit
end Check295.Scale125
