import Transfer295
import reader.Read295

/-! Combine the writer/reader certificate with the blank-tape transfer. -/
namespace Bell295
set_option autoImplicit false

theorem reader_to_halt {E : List Nat} {S : Queue}
    (writer : Writes seed E S) (reader : ReadCert 2 0 ([4,4,12,26] ++ E)) :
    ∃ n, 53561 < n ∧ FirstHalt n := by
  obtain ⟨_,_,trace,gate⟩ := reader_to_gate writer reader
  exact from_queue trace gate

#print axioms reader_to_halt
end Bell295
