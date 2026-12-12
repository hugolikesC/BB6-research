import gscore.Weights
import gscore.FullScore
import gtime.Exact

/-!
At every literal step exactly one of two bits changes, the parity of
the number of marked cells and the two-colouring of the control state.
The argument works before restricting to any arithmetic queue states.
-/
namespace Bell295.Clock
open Scoring
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def phase : State → Nat
  | .A | .B | .F => 0
  | .C | .D | .E | .Z => 1

private theorem rule {q q' : State} {r w : Bool} {d : Dir}
    (h : table q r = some (w,d,q')) :
    (wt w + phase q') % 2 = (wt r + phase q + 1) % 2 := by
  cases q <;> cases r <;> simp only [table] at h <;> cases h <;> decide

private theorem count_marks (i : Nat) (x : Bits) : prefixCount i x = marks x i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have b : wt (x 0) = bitMark (x 0) := by cases x 0 <;> rfl
    rw [prefixCount,marks,b,ih]

private theorem same_count {c : Conf} {s k : Nat} (l : Score c s) (r : HasScore c k) :
    s = k := by
  obtain ⟨a,b,⟨i,la⟩,⟨j,lb⟩,eq⟩ := l
  obtain ⟨u,check⟩ := r
  have a' := la (i+j+u) (by omega)
  have b' := lb (i+j+u) (by omega)
  rw [count_marks] at a' b'
  have e : wt c.here = bitMark c.here := by cases c.here <;> rfl
  have sum := (check (i+j+u) (by omega)).1
  omega

private theorem tick {c d : Conf} {s : Nat} (sc : Score c s) (st : tm c = some d) :
    ∃ k, Score d k ∧ (k+phase d.q)%2 = (s+phase c.q+1)%2 := by
  obtain ⟨l,r,hl,hr,rfl⟩ := sc
  unfold tm at st
  split at st
  · contradiction
  · cases st
    obtain ⟨p,hp,eq⟩ := hl.rest
    rename_i w q h
    have flip := rule h
    exact ⟨_,⟨_,_,hp,hr.bit w,rfl⟩,by dsimp; omega⟩
  · cases st
    obtain ⟨p,hp,eq⟩ := hr.rest
    rename_i w q h
    have flip := rule h
    exact ⟨_,⟨_,_,hl.bit w,hp,rfl⟩,by dsimp; omega⟩

private theorem ticks {c d : Conf} {s n : Nat} (sc : Score c s) (path : ReachesIn tm n c d) :
    ∃ k, Score d k ∧ (k+phase d.q)%2 = (s+phase c.q+n)%2 := by
  induction n generalizing c s with
  | zero =>
    change some c = some d at path
    cases path
    exact ⟨s,sc,rfl⟩
  | succ n ih =>
    change (tm c).bind (run tm n) = some d at path
    cases st : tm c with
    | none => rw [st] at path; contradiction
    | some u =>
      rw [st] at path
      obtain ⟨a,sa,flip⟩ := tick sc st
      obtain ⟨k,sk,rest⟩ := ih (c:=u) sa path
      exact ⟨k,sk,by omega⟩

theorem literal_parity {n z : Nat} {c : Conf}
    (path : ReachesIn tm n blank c) (sc : HasScore c z) :
    n%2 = (z+phase c.q)%2 := by
  have start : Score blank 0 := ⟨0,0,empty,empty,rfl⟩
  obtain ⟨k,count,eq⟩ := ticks start path
  rw [same_count count sc] at eq
  simpa only [blank,phase,Nat.zero_add] using eq.symm

#print axioms literal_parity
end Bell295.Clock

namespace Check295.Exact
open Bell295 Bell295.Clock
set_option autoImplicit false
set_option exponentiation.threshold 8192

private theorem raw_even {n z : Nat} {c : Conf}
    (path : ReachesIn tm n blank c) (halt : c.q = .Z)
    (sc : HasScore c z) (low : z%2^3072=scoreLow) : n%2=0 := by
  have odd : z%2=1 := by
    have dv : (2:Nat) ∣ 2^3072 := ⟨2^3071,by decide +kernel⟩
    rw [← Nat.mod_mod_of_dvd z dv,low]
    decide +kernel
  rw [literal_parity path sc,halt,Bell295.Clock.phase]
  omega

theorem even_time : exactTime%2=0 := by
  obtain ⟨n,c,z,_,first,path,halt,sc,_,data⟩ := scored295
  have h : ScoreData z hitExponent totalPower := data
  have even := raw_even path halt sc h.low
  rw [first_unique first first_halt_clock] at even
  exact even

#print axioms even_time
end Check295.Exact
