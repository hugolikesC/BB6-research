import score.Growth295
import score.Envelope295

/-!
The numerical premises needed for the outer binary length can be stated
entirely as integer inequalities. The origin is arbitrary, so the same
argument covers compatible machines that enter the queue at another point.
-/
namespace Bell295
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def IsLength (n k : Nat) := 0<k ∧ 2^(k-1) ≤ n ∧ n < 2^k
def BinaryScale (n r : Nat) := ∃ k, IsLength n k ∧ IsLength k r

theorem length_exists {n : Nat} (hn : 0<n) : ∃ k, IsLength n k := by
  have grow (k : Nat) : k < 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have aux (k : Nat) (h : n < 2^k) : ∃ j, IsLength n j := by
    induction k with
    | zero => rw [Nat.pow_zero] at h; omega
    | succ k ih =>
      by_cases lt : n < 2^k
      · exact ih lt
      · exact ⟨k+1,by omega,show 2^k ≤ n by omega,h⟩
  exact aux n (grow n)

theorem IsLength.unique {n k j : Nat} (a : IsLength n k) (b : IsLength n j) :
    k=j := by
  unfold IsLength at a b
  by_cases lt : k<j
  · have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show k ≤ j-1 by omega)
    omega
  by_cases gt : j<k
  · have := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show j ≤ k-1 by omega)
    omega
  omega

theorem BinaryScale.unique {n k j : Nat} (a : BinaryScale n k) (b : BinaryScale n j) :
    k=j := by
  obtain ⟨u,a,c⟩ := a
  obtain ⟨v,b,d⟩ := b
  have e := a.unique b
  subst v
  exact c.unique d

private theorem binary_sandwich {n d r b : Nat} (low : 2^d ≤ n)
    (high : n < 2^b) (pos : 0<r) (lo : 2^r ≤ 2*d) (hi : b < 2^r) :
    BinaryScale n r := by
  have hpow : 0 < (2:Nat)^d := Nat.pow_pos (by decide)
  obtain ⟨k,hk⟩ := length_exists (show 0<n by omega)
  refine ⟨k,hk,pos,?_,?_⟩
  · have kd : d < k := by
      by_cases h : k ≤ d
      · have he := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) h
        have := hk.2.2
        omega
      omega
    have pr : (2:Nat)^r = 2^(r-1)*2 := by
      conv => lhs; rw [show r=r-1+1 by omega]
      exact Nat.pow_succ _ _
    omega
  · by_cases h : b ≤ k-1
    · have he := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) h
      have := hk.2.1
      omega
    omega

theorem tailOnes_eq (n : Nat) : tailOnes n = fibB (n+1) + n + n%2 + 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|k
    · rfl
    · rfl
    · have hk := ih k (by omega)
      have f : fibB (k+2+1) = fibB (k+2) + fibB (k+1) + 2 := rfl
      change tailOnes (k+2) = fibB (k+2+1) + (k+2) + (k+2)%2 + 2
      rw [tailOnes,f]
      omega

private theorem list_floor (Q : List Nat) (all : ∀ v ∈ Q, 1 ≤ v) : Q.length ≤ Q.sum := by
  induction Q with
  | nil => exact Nat.le_refl _
  | cons v Q ih =>
    have hv := all v (by simp)
    have h := ih (by intro z hz; exact all z (by simp [hz]))
    rw [List.length_cons,List.sum_cons]
    omega

theorem Gate.score_upper {s : Queue} (gate : Gate s) (vld : Valid s) :
    queueScore s ≤ 18*s.Q.sum := by
  have eq := gate.score_balance
  have length := list_floor s.Q vld.2.2.2.2
  have tau := tailOnes_eq s.n
  have b := B_lower s.n
  have c := B_lower (s.n+1)
  have z : fibB (s.n+2) = fibB (s.n+1) + fibB s.n + 2 := rfl
  obtain ⟨v,Q,he,hn,hv⟩ := gate
  have qt : s.Q = v::Q := congrArg Queue.Q he
  have qv : v ≤ s.Q.sum := by rw [qt,List.sum_cons]; omega
  omega

private theorem register_cap {s : Queue} (gate : Gate s) :
    register s ≤ 2^(s.n+3) := by
  have cap (k : Nat) : fibB k + 2 ≤ 2^(k+2) := by
    induction k with
    | zero => decide
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k =>
        have prev := fibB_succ_gt k
        change fibB (k+1)+2 ≤ 2^(k+3) at ih
        change fibB (k+2)+2 ≤ 2^((k+3)+1)
        rw [fibB,Nat.pow_succ]
        omega
  obtain ⟨v,Q,eq,_,_⟩ := gate
  have x : s.x=1 := congrArg Queue.x eq
  have h : fibB (s.n+1)+2 ≤ 2^(s.n+3) := cap (s.n+1)
  unfold register
  omega

theorem Weighted.general_terminal {origin s : Queue} {E past : List Nat} {e : Nat}
    (tr : Weighted origin E s e) (gate : Gate s)
    (hist : origin.Q ++ E = past ++ s.Q) :
    fib (s.n+4) = 1 + register origin + past.sum + past.length + E.length ∧
    2*e + s.n + past.length = 3*E.length + origin.n ∧
    s.Q.length + past.length = origin.Q.length + E.length := by
  have hsum := congrArg List.sum hist
  rw [raw_sum_append,raw_sum_append] at hsum
  have len := congrArg List.length hist
  rw [List.length_append,List.length_append] at len
  have ⟨first,second⟩ := tr.ledger
  obtain ⟨v,Q,eq,_,_⟩ := gate
  have hx : s.x = 1 := congrArg Queue.x eq
  have f : fibB (s.n+1) + 2 = fib (s.n+4) := B_fib (s.n+1)
  unfold potential at first
  unfold register
  omega

/-- Exact linear inequalities sufficient for the outer binary length r.
The two powers of two are formal naturals and need never be evaluated. -/
def ScaleBounds (origin s : Queue) (past : List Nat) (r : Nat) :=
  0<r ∧ 1 ≤ origin.Q.sum ∧ origin.Q.sum ≤ 256 ∧
  2^r + 3*(1 + register origin + past.sum + s.n + 2*past.length) ≤
    3*fib (s.n+4) + origin.n + 2*credit origin ∧
  3*fib (s.n+4) + origin.n + 2*(s.n+12) ≤
    2*2^r + 3*(1 + register origin + past.sum) + 4*past.length + s.n

/-- Include scores within two marks of the 1RZ convention. -/
def NearScore (s : Queue) (k : Nat) := k ≤ queueScore s+2 ∧ queueScore s ≤ k+2

theorem Writes.scale {origin s : Queue} {past E : List Nat} {r k : Nat}
    (trace : Writes origin E s) (vld : Valid origin) (gate : Gate s)
    (hist : origin.Q ++ E = past ++ s.Q) (bounds : ScaleBounds origin s past r)
    (near : NearScore s k) : BinaryScale k r := by
  have good := trace.valid vld
  obtain ⟨e,tr⟩ := trace.weighted
  obtain ⟨_,upper,d,eq,lower⟩ := tr.envelope
  have last := tr.general_terminal gate hist
  have credit_end : credit s = s.n := by
    obtain ⟨v,Q,hs,_,_⟩ := gate
    have hx : s.x = 1 := congrArg Queue.x hs
    unfold credit
    rw [hx]
    simp
  obtain ⟨pos,small,large,low,high⟩ := bounds
  have hd : 2^r ≤ 2*d := by omega
  have he : e+s.n+11 < 2^r := by omega
  have bot := gate.score_lower
  have top := gate.score_upper good
  unfold NearScore at near
  have qp := list_floor s.Q good.2.2.2.2
  have ql := good.2.2.2.1
  have lo : 2^d ≤ k := by
    have h := Nat.mul_le_mul_right (2^d) small
    rw [Nat.one_mul] at h
    omega
  have hi : k < 2^(e+s.n+11) := by
    have hn : 3 ≤ s.n := by obtain ⟨_,_,_,h,_⟩ := gate; exact h
    have enough : 64 ≤ (2:Nat)^(s.n+3) :=
      Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 6 ≤ s.n+3 by omega)
    have limit : origin.Q.sum + 4*2^(s.n+3) ≤ 2^(s.n+6) := by
      rw [show s.n+6=(s.n+3)+3 by omega,Nat.pow_add 2 (s.n+3) 3,
          show (2:Nat)^3=8 by decide]
      omega
    have a := upper _ (register_cap gate)
    have b := Nat.mul_le_mul_right (2^e) limit
    have p : (2:Nat)^(e+s.n+11) = 2^(s.n+6)*2^e*32 := by
      rw [show e+s.n+11=(s.n+6+e)+5 by omega,Nat.pow_add,Nat.pow_add]
    rw [p]
    omega
  exact binary_sandwich lo hi pos hd he

#print axioms Writes.scale
end Bell295
