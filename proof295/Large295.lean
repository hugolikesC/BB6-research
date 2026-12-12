import Solved295
import score.Growth295

/-! A lower bound on both score and clock that requires no estimate of
the individual sweep durations or of the last queue level. -/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem length_matches {q margin i j : Nat} {ms : List Writer.Mark} {vs : List Nat}
    (h : Writer.Matches q margin i ms vs j) : vs.length = ms.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem solved295_large :
    ∃ n d k, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧ HasScore d k ∧
      644 * 2^(10^250) ≤ k ∧ k ≤ n := by
  obtain ⟨s,vs,e,w,ma⟩ := Writer.produced
  have h : Check295.Pass Check295.start (Writer.expand Writer.runs) := by
    rw [← Writer.literalRuns_eq]
    exact Check295.literal_pass
  have hp := Check295.lift_writer_entries ma Check295.size_bound h
  have read : ReadCert 2 0 ([4,4,12,26] ++ (Writer.warmOutputs ++ vs)) := by
    rw [← List.append_assoc]
    exact warm_reader vs hp
  have big : 10^250 ≤ (Writer.warmOutputs ++ vs).length / 2 := by
    rw [List.length_append,warm_count,length_matches ma,← Writer.literalRuns_eq,
      Check295.expand_length,Check295.literal_count]
    decide +kernel
  obtain ⟨n,d,k,first,raw,hd,sc,lower,upper⟩ := reader_large w read
  have pow := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) big
  exact ⟨n,d,k,first,raw,hd,sc,
    Nat.le_trans (Nat.mul_le_mul_left 644 pow) lower,upper⟩

#print axioms solved295_large
end Bell295
