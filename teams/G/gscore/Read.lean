import gscore.Walk
import gscore.Trace
import warm.Reader295

/-!
The direct scan and the accelerated scan use the same endpoint relation.
The warm step and the comparison induction are endpoint variants of
`warm.Scan295` and `jumps.Lift295` respectively.
-/
namespace Bell295.AtGate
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

theorem warm_reads : Reads 2 0 (seed.Q ++ Writer.warmOutputs) 7558 2 :=
  scan_reads start_ok warm_scan

end Bell295.AtGate

namespace Check295.Exact
open Bell295 Bell295.Writer Bell295.AtGate
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem lift_safe {ms : List Mark} {vs : List Nat} {e f margin : Nat} {z : Cursor}
    (cmp : Comparison) (mg : margin ≤ H) (matchers : Matches q margin e ms vs f)
    (n t : Nat) (ready : Ready n t) (lo : 7000 ≤ n)
    (bound : n+7*ms.length+100 ≤ H) (nonneg : (t:Int)*M ≤ phase n e)
    (passes : Follows (cursor n t e) ms z) :
    ∃ a b, Reads n t vs a b ∧ cursor a b f = z ∧ Ready a b ∧
      7000 ≤ a ∧ a+100 ≤ H ∧ (b:Int)*M ≤ phase a f := by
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
    (bound : 7558+7*ms.length+100 ≤ H)
    (follow : Follows start ms (cursor n 1 e))
    (cover : Covers q margin e ⟨3,1⟩ v) (bad : hit 3 1 (phase n e)) :
    Reads 7558 2 vs n 1 ∧ 3 ≤ n ∧ 2*fibB (n+2) ≤ v := by
  obtain ⟨a,b,trace,eq,_,lo,hi,phaseLo⟩ :=
    lift_safe cmp mg matchers 7558 2 start_ready (by decide) bound (by decide) follow
  obtain ⟨ha,hb⟩ := cursor_inj eq
  subst a
  subst b
  have g := (cmp (t:=1) (m:=⟨3,1⟩) lo hi (by decide) (by decide) mg cover phaseLo).2.2.2.1 bad
  rw [show n-1+1=n by omega] at g
  exact ⟨trace,by omega,g⟩

#print axioms last_read
end Check295.Exact
