import warm.Records295
import writer.Definitions

/-!
The exact same Writer.warmOutputs serves both the producer proof and
the prefix of the reader. Every item is checked before the next one.
-/
namespace Bell295
open WarmReader
set_option autoImplicit false
set_option maxRecDepth 40000

theorem warm_anchor :
    (Writer.warm 10252).isSome = true ∧ Writer.anchor.n = 18 ∧ Writer.anchor.x = 8850 ∧
    Writer.anchor.q = Writer.baseSum ∧ Writer.warmOutputs.length = 20480 := by
  obtain ⟨w,hw,fit,len,_⟩ := verified
  have eq : Writer.anchor = w := by simp [Writer.anchor,hw]
  unfold Writer.warmOutputs
  rw [eq,hw,List.length_reverse]
  exact ⟨rfl,fit.1,fit.2.1,fit.2.2.1,len⟩

theorem warm_count : Writer.warmOutputs.length = 20480 :=
  warm_anchor.2.2.2.2

theorem warm_scan :
    scan ([4,12,26,49] ++ Writer.warmOutputs) start 1 = some (48586,1) := by
  obtain ⟨w,hw,_,_,checked⟩ := verified
  have eq : Writer.anchor = w := by simp [Writer.anchor,hw]
  unfold Writer.warmOutputs
  rw [eq]
  exact feed_scan checked

theorem warm_reader (tail : List Nat) (h : ReadCert 48586 1 tail) :
    ReadCert 4 1 ([4,12,26,49] ++ Writer.warmOutputs ++ tail) :=
  scan_ok start_ok warm_scan tail h

#print axioms warm_anchor
#print axioms warm_reader
end Bell295
