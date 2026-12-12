import jumps.Full295
import score.Growth295
import jumps.Size295
import writer.Certificate
import warm.Reader295
import Compare295

/-!
Use the size of the certified writer segment alone for a numerical lower
bound. This argument needs only the final cursor pass. It does not need
the location of the hit within the certified segment or any scale estimate.
-/
namespace Check295
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

private theorem match_length {q margin e f : Nat} {ms : List Mark} {vs : List Nat}
    (m : Matches q margin e ms vs f) : ms.length = vs.length := by
  induction m with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

private theorem run_bound {origin : List Nat} {t : Queue} {exponent : Nat}
    (writer : Writes seed origin t)
    (reader : ReadCert 2 0 ([4,4,12,26] ++ origin))
    (bound : 2*exponent ≤ origin.length) :
    ∃ n d k, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧ HasScore d k ∧
      2^exponent < k ∧ k ≤ n := by
  obtain ⟨n,d,k,halt,raw,z,score,large,le⟩ := reader_large writer reader
  have lo : 2^exponent ≤ (2:Nat)^(origin.length/2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0 < (2:Nat)^exponent := Nat.pow_pos (by decide)
  exact ⟨n,d,k,halt,raw,z,score,by omega,le⟩

theorem large_from_pass (passed : Pass start (expand literalRuns)) :
    ∃ n d k, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧ HasScore d k ∧
      2^(10^250) < k ∧ k ≤ n := by
  rw [literalRuns_eq] at passed
  obtain ⟨s,vs,e,writer,matched⟩ := produced
  have ok := lift comparison (show Matches q margin 0 (expand runs) vs e from matched)
    size_bound (by decide) passed
  have read := warm_reader vs ok
  rw [List.append_assoc] at read
  apply run_bound (exponent:=10^250) writer read
  have enough : 2*10^250 ≤ (expand runs).length := by
    rw [← literalRuns_eq,expand_length,literal_count]
    decide
  rw [List.length_append,← match_length matched]
  exact Nat.le_trans enough (Nat.le_add_left _ _)

#print axioms large_from_pass
end Check295

namespace Check295
open Bell295
set_option autoImplicit false
set_option exponentiation.threshold 1024

theorem huge_halt :
    ∃ n d k, FirstHalt n ∧ ReachesIn tm n blank d ∧ d.q = .Z ∧ HasScore d k ∧
      2^(10^250) < k ∧ k ≤ n :=
  large_from_pass literal_pass

#print axioms huge_halt
end Check295
