import gscore.Gate
import gscore.Leading

/-!
Combine the exact trajectory, the terminal ledger and the uniform
sum window. The original prefix sum A counts the four seed values
and every original preceding emission exactly once.
-/
namespace Check295.Exact
open Bell295 Bell295.Aging Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def powerAt (n L A : Nat) := (n-1) + L + 3*((fib (n+4) - n - 7 - A - 2*L)/2)

private theorem length_step {s t : Queue} {E : List Nat} (h : Step s E t) :
    t.n + s.Q.length ≤ s.n + t.Q.length := by
  cases h <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

private theorem length_trace {s t : Queue} {E : List Nat} (h : Writes s E t) :
    t.n + s.Q.length ≤ s.n + t.Q.length := by
  induction h with
  | done => omega
  | next st _ ih =>
    have := length_step st
    omega

theorem terminal_power {s : Queue} {E past : List Nat} {e : Nat}
    (path : Weighted seed E s e) (g : Gate s) (hist : seed.Q ++ E = past ++ s.Q) :
    e = powerAt s.n past.length past.sum ∧
    s.Q.length + 4 + past.sum + 2*past.length = fib (s.n+4) ∧
    (fib (s.n+4) - s.n - 7 - past.sum - 2*past.length)%2 = 0 := by
  obtain ⟨a,b,c⟩ := path.terminal g hist
  have h := length_trace path.writes
  change s.n + 4 ≤ 1 + s.Q.length at h
  obtain ⟨_,_,_,hn,_⟩ := g
  unfold powerAt
  omega

theorem Witness.digits {s : Queue} {E past vs : List Nat} (h : Witness s E past vs) :
    let e := powerAt hitLevel (hitIndex+4) past.sum
    Weighted seed E s e ∧ HasTop (queueScore s) (e+10) ∧
    s.Q.length + 4 + past.sum + 2*(hitIndex+4) = fib (hitLevel+4) := by
  obtain ⟨v,w,F,_,he,more,_⟩ := h.split
  obtain ⟨e,path,top⟩ := from_checkpoint more h.gate
  rw [← he] at path
  obtain ⟨value,len,_⟩ := terminal_power path h.gate h.history
  rw [h.level,h.length] at value len
  rw [value] at top path
  exact ⟨path,top,len⟩

/-- Both the index and the level are exact, and the score is read from
the same raw execution that proves the first halt. -/
theorem first_halt_digits :
    ∃ time tape s E past vs, FirstHalt time ∧ ReachesIn tm time blank tape ∧ tape.q = .Z ∧
      HasScore tape (queueScore s) ∧ queueScore s ≤ time ∧
      Witness s E past vs ∧
      HasTop (queueScore s) (powerAt hitLevel (hitIndex+4) past.sum + 10) := by
  obtain ⟨s,E,past,vs,h⟩ := witnessed
  obtain ⟨time,tape,_,first,path,halt,score⟩ := from_queue_scored h.written h.gate
  exact ⟨time,tape,s,E,past,vs,first,path,halt,score,score.le_steps path,h,h.digits.2.1⟩

#print axioms first_halt_digits
end Check295.Exact
