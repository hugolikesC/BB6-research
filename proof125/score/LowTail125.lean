import score.LowMass125
import score.Ratios295
import gscore.Residues

/-!
A constant bound on every consumed original forces a long run of ordinary
pairs immediately before the gate. The quantitative hypothesis below uses
the exact 125 ratio, which needs the sharper 8/3 Fibonacci estimate.
-/
namespace Bell295.Low125
open Bell295.ExactSum Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem prev_bound (n : Nat) (hn : 3 ≤ n) :
    3*fib (n+4) ≤ 8*(fibB (n-1)+2) := by
  rw [B_fib,show n-1+3=n+2 by omega]
  cases n with
  | zero => omega
  | succ m =>
    change 3*fib (m+5) ≤ 8*fib (m+3)
    have h : fib m ≤ fib (m+1) := by
      cases m with
      | zero => decide
      | succ a => exact Nat.le_add_right _ _
    have a : fib (m+2)=fib (m+1)+fib m := rfl
    have b : fib (m+3)=fib (m+2)+fib (m+1) := rfl
    have c : fib (m+4)=fib (m+3)+fib (m+2) := rfl
    have d : fib (m+5)=fib (m+4)+fib (m+3) := rfl
    omega

private theorem start (P : Nat) : Stable seed125 P := by
  constructor
  · change 6 ≤ 3 + P + 3 + 3
    omega
  · intro i h
    change 6 ≤ 3+2 at h
    omega
  · intro h
    contradiction

private theorem wide {s : Queue} {past : List Nat} {r q k : Nat}
    (hs : 3 ≤ s.n) (long : 2*k+9000 ≤ past.length) (scale : Ratios125 s past r q) :
    (past.sum+past.length+8626)/2+s.n+4+2*k ≤ fibB (s.n-1)+2 := by
  have w := prev_bound s.n hs
  unfold Ratios125 Ratios at scale
  omega

theorem Past.residue {s : Queue} {past E : List Nat} {k value r q : Nat}
    (h : Past past k value) (path : Writes seed125 E s) (g : Gate s)
    (hist : seed125.Q++E=past++s.Q) (long : 2*k+9000 ≤ past.length)
    (scale : Ratios125 s past r q) : residueAt s k := by
  let P := (past.sum+past.length+8626)/2
  have bound (v) (hv : v ∈ past) : v ≤ P := by
    have := h.bound v hv
    unfold P
    omega
  have prior : Earlier s.Q.length (P+credit seed125) (seed125.Q++E) := by
    rw [hist]
    exact earlier_mono (earlier_history _ bound) (Nat.le_add_right _ _)
  have st := stable_of_writes path (start P) prior
  obtain ⟨_,_,eq,hn,_⟩ := g
  have one : s.x=1 := congrArg Queue.x eq
  exact st.last one k (by simpa [credit,one] using wide hn long scale)

private theorem fib_rel (n : Nat) : fib (n+4) = 2*fib (n+2) + fib (n+1) := by
  have a : fib (n+4) = fib (n+3) + fib (n+2) := rfl
  have b : fib (n+3) = fib (n+2) + fib (n+1) := rfl
  omega

theorem Past.mass_eq {past : List Nat} {k value : Nat} (h : Past past k value) :
    EqM (2^(3*k)) (49*past.sum+(49*(past.length+8626)+value)) 36 := by
  obtain ⟨z,hz⟩ := h.mass
  rw [hz]
  simp [EqM]

/-- The additive constant is specific to seed125. The general residue
proof for the last gate and the modular toolkit are from teams/G/gscore. -/
theorem score_eq {s : Queue} {k L D : Nat}
    (g : Gate s) (last : residueAt s k)
    (len : s.Q.length+9+D+2*L=fib (s.n+4)) :
    EqM (2^(3*k)) (49*queueScore s + (49*D+98*L+336*fib (s.n+2)+322*fib (s.n+1)))
      (2048+49*(s.n+s.n%2)) := by
  have bal := g.score_balance
  rw [tailOnes_eq] at bal
  obtain ⟨_,_,_,hn,_⟩ := g
  obtain ⟨z,e⟩ := last
  have a := B_fib (s.n-2)
  have b := B_fib (s.n-1)
  have c := B_fib s.n
  have d : fibB (s.n+1) + 2 = fib (s.n+4) := B_fib (s.n+1)
  rw [show s.n-2+3=s.n+1 by omega] at a
  rw [show s.n-1+3=s.n+2 by omega] at b
  have f : fib (s.n+3) = fib (s.n+2) + fib (s.n+1) := rfl
  have j := fib_rel s.n
  have form : 49*queueScore s + (49*D+98*L+336*fib (s.n+2)+322*fib (s.n+1)) =
      2048+49*(s.n+s.n%2) + 2^(3*k)*(16*z) := by
    rw [Nat.mul_left_comm (2^(3*k)) 16]
    omega
  rw [form]
  simp [EqM]

theorem weight_eq {s : Queue} {k L D e : Nat}
    (eq : 2*e + s.n + 4*L + 37 + 3*D = 3*fib (s.n+4)) :
    EqM (2^(3*k)) (49*(2*e)+(49*s.n+196*L+1813+3*(49*D)))
      (147*(2*fib (s.n+2)+fib (s.n+1))) := by
  rw [fib_rel] at eq
  have h : 49*(2*e)+(49*s.n+196*L+1813+3*(49*D)) =
      147*(2*fib (s.n+2)+fib (s.n+1)) := by omega
  rw [h]
  exact EqM.self _ _

#print axioms Past.residue
#print axioms score_eq
end Bell295.Low125
