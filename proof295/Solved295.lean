import reader.Combined295
import jumps.Full295
import jumps.Size295
import WithLift295
import warm.Reader295
import writer.Certificate

/-! The line 295 theorem starts on a blank tape and counts the transition into Z.
The numerical evidence in this module has no external premises. -/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem arith_ok : ∃ S E, Writes seed E S ∧ ReadCert 2 0 ([4,4,12,26] ++ E) := by
  obtain ⟨s,vs,e,w,ma⟩ := Writer.produced
  have h : Check295.Pass Check295.start (Writer.expand Writer.runs) := by
    rw [← Writer.literalRuns_eq]
    exact Check295.literal_pass
  have hp := Check295.lift_writer_entries ma Check295.size_bound h
  refine ⟨s, Writer.warmOutputs ++ vs, w, ?_⟩
  rw [← List.append_assoc]
  exact warm_reader vs hp

theorem solved295 : ∃ n, 53561 < n ∧ FirstHalt n := by
  obtain ⟨s,E,w,r⟩ := arith_ok
  exact reader_to_halt w r

#print axioms arith_ok
#print axioms solved295
end Bell295
