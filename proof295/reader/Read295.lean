import reader.Cross295

/-!
A finite read certificate checks successful reads up through the first gate.
The queue following the gate entry is intentionally unconstrained.
-/
namespace Bell295
set_option autoImplicit false

inductive ReadCert : Nat → Nat → List Nat → Prop
 | hit {n t v : Nat} {Q : List Nat} (bad : Hits n t v) : ReadCert n t (v::Q)
 | read {n t v m : Nat} {Q : List Nat}
     (ok : AllClear n t v) (cross : Cross n t v m)
     (tail : ReadCert (m+waitFor n t v m) (waitFor n t v m) Q) :
     ReadCert n t (v::Q)

theorem ReadCert.append {n t : Nat} {Q : List Nat} (h : ReadCert n t Q)
    (R : List Nat) : ReadCert n t (Q ++ R) := by
  induction h with
  | hit bad => exact .hit bad
  | read ok cross _ ih => exact .read ok cross ih

theorem ReadCert.sound {n t : Nat} {Q : List Nat} (h : ReadCert n t Q)
    (ready : Ready n t) : GhostHalt (pending n t Q) := by
  induction h with
  | hit bad => exact pending_hit ready bad
  | read ok cross _ ih =>
    exact pending_clear ready ok (take_to_cross ready cross (ih (next_ready ready cross).1))

theorem reader_start {E : List Nat} (reader : ReadCert 2 0 ([4,4,12,26] ++ E)) :
    GhostHalt (extend seed E) := by
  have ready : Ready 2 0 := by unfold Ready; omega
  refine .prev (.up 1 4 ([4,4,12,26] ++ E) (by decide) (by decide))
    (.prev (.pair 2 2 _ (by decide) (by decide) (by decide)) ?_)
  exact reader.sound ready

theorem reader_continues {E : List Nat} {S : Queue}
    (writer : Writes seed E S) (reader : ReadCert 2 0 ([4,4,12,26] ++ E)) :
    ∃ F u, Writes S F u ∧ Gate u := by
  simpa only [extend_nil] using (writer.forward (reader_start reader)).realize []

theorem reader_to_gate_full {E : List Nat} {S : Queue}
    (writer : Writes seed E S) (reader : ReadCert 2 0 ([4,4,12,26] ++ E)) :
    ∃ F u, Writes seed (E ++ F) u ∧ Gate u :=
  writer.transfer (reader_start reader)

theorem reader_to_gate {E : List Nat} {S : Queue}
    (writer : Writes seed E S) (reader : ReadCert 2 0 ([4,4,12,26] ++ E)) :
    ∃ emissions u, Writes seed emissions u ∧ Gate u := by
  obtain ⟨F,u,trace,g⟩ := reader_to_gate_full writer reader
  exact ⟨_,u,trace,g⟩

end Bell295
