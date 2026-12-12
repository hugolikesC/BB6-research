import reader.Control295
namespace Bell295
set_option autoImplicit false

theorem Step.valid {s t : Queue} {E : List Nat} (step : Step s E t)
    (v : Valid s) : Valid t := by
  cases step with
  | up n x Q hn hx =>
    obtain ⟨_,_,_,len,all⟩ := v
    change 4 ≤ Q.length at len
    change ∀ v ∈ Q, 1 ≤ v at all
    have r : 1 ≤ upV Q x := by unfold upV; omega
    simp [Valid]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro z e
    rcases e with part|values
    · exact all _ part
    · omega
  | take n u Q hn =>
    simp [Valid] at v
    have r : 1 ≤ takeV n u Q := by unfold takeV; omega
    have all := v.2.2.2.2
    simp [Valid]
    refine ⟨by omega,by omega,?_⟩
    intro z e
    rcases e with part|values
    · exact all _ part
    · omega
  | pair n x Q hn lo hi =>
    simp [Valid] at v
    have a : 1 ≤ pair1 n x Q := by unfold pair1; have := B_lower n; omega
    have b : 1 ≤ pair2 n x Q := by unfold pair2; omega
    have all := v.2.2.2.2
    simp [Valid]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro z e
    rcases e with part|values
    · exact all _ part
    · omega
  | small n u Q hn hv =>
    simp [Valid] at v
    have a : 1 ≤ small1 n u Q := by unfold small1; have := B_lower n; omega
    have b : 1 ≤ small2 n u Q := by unfold small2; omega
    have all := v.2.2.2.2
    simp [Valid]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro z e
    rcases e with part|values
    · exact all _ part
    · omega
  | mid n u Q hn lo hi =>
    simp [Valid] at v
    have a : 1 ≤ enter1 u Q := by unfold enter1; omega
    have b : 1 ≤ exit1 n u Q := by unfold exit1; have := B_lower (n+1); omega
    have all := v.2.2.2.2
    simp [Valid]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro z e
    rcases e with part|values
    · exact all _ part
    · omega
  | large n u Q hn lo hi =>
    simp [Valid] at v
    have p : fibB n ≤ fibB (n+2) := by rw [fibB]; omega
    have a : 1 ≤ enter1 u Q := by unfold enter1; omega
    have b : 1 ≤ enter2 n u Q := by unfold enter2; omega
    have c : 1 ≤ exit2 n u Q := by unfold exit2; omega
    have d : 1 ≤ return2 n u Q := by unfold return2; omega
    have all := v.2.2.2.2
    simp [Valid]
    refine ⟨by omega,?_⟩
    intro z e
    rcases e with part|values
    · exact all _ part
    · omega

theorem Writes.valid {s t : Queue} {E : List Nat} (w : Writes s E t)
    (v : Valid s) : Valid t := by
  induction w with
  | done => exact v
  | next h _ ih => exact ih (h.valid v)

theorem Writes.trans {s t u : Queue} {a b : List Nat}
    (w : Writes s a t) (v : Writes t b u) : Writes s (a ++ b) u := by
  induction w with
  | done => exact v
  | next h _ ih => rw [List.append_assoc]; exact .next h (ih v)

end Bell295
