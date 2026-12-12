import gscore.Exponent
import gscore.Read
import writer.Certificate
import writer.ChunkEq
import Compare295

/-!
Retain the exact endpoint and the original, unincremented prefix. All
witnesses are on the same path, including the anchor and its continuation.
-/
namespace Check295.Exact
open Bell295 Bell295.AtGate Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def anchored : Queue := ⟨14,anchor.cfg.Q,1272⟩

theorem warm_path : Writes seed warmOutputs anchored := setup.1
theorem anchor_sum : anchored.Q.sum = baseSum := setup.2

def Positioned : Prop := Follows start (expand leadIn) (cursor hitLevel 1 hitExponent)

/-- A path through the writer anchor and the first gate. The last two
emissions of the writer are exactly the first two entries still unread. -/
structure Witness (s : Queue) (E past vs : List Nat) : Prop where
  written : Writes seed E s
  gate : Gate s
  history : seed.Q ++ E = past ++ s.Q
  level : s.n = hitLevel
  length : past.length = hitIndex + 4
  prior : past = seed.Q ++ warmOutputs ++ vs
  marks : Matches baseSum margin 0 (expand leadIn) vs hitExponent
  split : ∃ (v w : Nat) (F : List Nat),
    s = ⟨hitLevel,v::w::F,1⟩ ∧ E = warmOutputs ++ ((vs ++ [v,w]) ++ F) ∧
    Writes anchored ((vs ++ [v,w]) ++ F) s ∧
    Covers baseSum margin hitExponent ⟨3,1⟩ v ∧
    Covers baseSum margin (hitExponent+3) ⟨1,1⟩ w ∧
    2*fibB (hitLevel+2) ≤ v
  reads : Reads 2 0 past hitLevel 1

private theorem last_shape {q mg e f : Nat} {ys : List Nat}
    (h : Matches q mg e (expand lastTwo) ys f) :
    ∃ v w, ys = [v,w] ∧ Covers q mg e ⟨3,1⟩ v ∧ Covers q mg (e+3) ⟨1,1⟩ w := by
  change Matches q mg e [⟨3,1⟩,⟨1,1⟩] ys f at h
  cases h with
  | cons c tail =>
    cases tail with
    | cons d stop =>
      cases stop
      exact ⟨_,_,rfl,c,d⟩

private theorem prefix_output :
    ∃ s vs v w, Writes anchored (vs ++ [v,w]) s ∧
      Matches baseSum margin 0 (expand leadIn) vs hitExponent ∧
      Covers baseSum margin hitExponent ⟨3,1⟩ v ∧
      Covers baseSum margin (hitExponent+3) ⟨1,1⟩ w := by
  obtain ⟨all,s,f,path,ma⟩ := produce_sound represents_anchor produced_runs
  rw [← literalRuns_eq,literal_split,Check295.expand_append] at ma
  obtain ⟨vs,ys,z,eq,m,h⟩ := split_matches ma
  have hz := (matches_size m).2
  rw [Nat.zero_add,lead_weight] at hz
  subst z
  obtain ⟨v,w,rfl,c,d⟩ := last_shape h
  subst all
  exact ⟨s,vs,v,w,path,m,c,d⟩

theorem prior_length {vs : List Nat}
    (m : Matches baseSum margin 0 (expand leadIn) vs hitExponent) :
    (seed.Q ++ warmOutputs ++ vs).length = hitIndex + 4 := by
  rw [List.length_append,List.length_append,(matches_size m).1,lead_count,warm_count]
  decide +kernel

private theorem prior_reads {vs : List Nat} {v : Nat} (follow : Positioned)
    (m : Matches baseSum margin 0 (expand leadIn) vs hitExponent)
    (c : Covers baseSum margin hitExponent ⟨3,1⟩ v) :
    Reads 2 0 (seed.Q ++ warmOutputs ++ vs) hitLevel 1 ∧
      3 ≤ hitLevel ∧ 2*fibB (hitLevel+2) ≤ v := by
  have hq : baseSum = q := by decide +kernel
  rw [hq] at m c
  obtain ⟨r,lo,big⟩ :=
    last_read comparison (by decide +kernel : margin ≤ H) m lead_bound follow c cursor_hits
  exact ⟨warm_reads.append r,lo,big⟩

theorem exact_gate_of (follow : Positioned) :
    ∃ s E past vs, Witness s E past vs := by
  obtain ⟨u,vs,v,w,path,m,c,d⟩ := prefix_output
  obtain ⟨r,lo,big⟩ := prior_reads follow m c
  have h := warm_path.trans path
  have hist : seed.Q ++ (warmOutputs ++ (vs ++ [v,w])) =
      (seed.Q ++ warmOutputs ++ vs) ++ [v,w] := by simp only [List.append_assoc]
  obtain ⟨F,tail,gate⟩ := AtGate.reach h hist r lo big
  have extra := path.trans tail
  refine ⟨_,_,_,vs,warm_path.trans extra,gate,?_,rfl,prior_length m,rfl,m,?_,r⟩
  · change seed.Q ++ (warmOutputs ++ ((vs ++ [v,w]) ++ F)) =
      seed.Q ++ warmOutputs ++ vs ++ (v::w::F)
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · exact ⟨v,w,F,rfl,rfl,extra,c,d,big⟩

#print axioms exact_gate_of
end Check295.Exact
