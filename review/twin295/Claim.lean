import Twin
import reader.Combined295

namespace Bell295
set_option autoImplicit false

/-- Two raw first halts from a writer proof and a successful reader.
The full tape differs at exactly the second cell to the left of the final head. -/
theorem two_from_arithmetic {E : List Nat} {S : Queue} (writer : Writes seed E S)
    (reader : ReadCert 2 0 ([4,4,12,26] ++ E)) :
    ∃ m k l r, 53561 < m+2*k ∧ 2*k+2 ≤ m ∧
    ReachesIn tm (m+2*k) blank (after true l r) ∧
    ReachesIn twin m blank (after false l r) ∧
    (∀ t, t < m+2*k → ¬ StopsAt tm blank t) ∧
    (∀ t, t < m → ¬ StopsAt twin blank t) := by
  obtain ⟨n,bound,⟨d,h,hd⟩,_⟩ := reader_to_halt writer reader
  have live : Active blank := by simp [Active,blank]
  obtain ⟨m,k,l,r,ha,hb,le⟩ := coupled n blank live (.inl ⟨d,h,hd⟩)
  have full : StopsAt tm blank (m+2*k) := ⟨_,ha,rfl⟩
  exact ⟨m,k,l,r, Nat.lt_of_lt_of_le bound (peel stop_tm full h).1, le, ha, hb,
    fun _ lt f => Nat.not_le_of_gt lt (peel stop_tm f ha).1,
    fun _ lt f => Nat.not_le_of_gt lt (peel stop_twin f hb).1⟩

#print axioms two_from_arithmetic
end Bell295
