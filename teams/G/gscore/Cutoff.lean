import gscore.Tail
import gscore.Assemble
import score.Numeric295

/-!
The last mark before the gate entry has weight one. Therefore every
consumed original, including the last, is at most half the upper sum
scale. The independently checked Fibonacci ratio leaves ample room
for 1,024 pairs at the penultimate level.
-/
namespace Check295.Exact
open Bell295 Bell295.Writer Bell295.ExactSum
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192

private def EndsSmall (bs : List Batch) : Prop :=
  ∃ rest, expand bs = rest ++ [⟨1,0⟩]

private theorem keep_right {xs ys : List Batch} (h : EndsSmall ys) :
    EndsSmall (xs ++ ys) := by
  obtain ⟨r,hr⟩ := h
  exact ⟨expand xs ++ r,by rw [Check295.expand_append,hr,List.append_assoc]⟩

private theorem end_mark : EndsSmall leadIn := by
  have edge : EndsSmall partialLeaf := by
    have h : partialLeaf = partialLeaf.dropLast ++ [.one 1 0] := by decide +kernel
    refine ⟨expand partialLeaf.dropLast,?_⟩
    exact (congrArg expand h).trans (Check295.expand_append _ _)
  unfold leadIn
  exact keep_right (keep_right (keep_right (keep_right (keep_right
    (keep_right (keep_right edge))))))

private theorem le_sum {v : Nat} {L : List Nat} (mem : v ∈ L) : v ≤ L.sum := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    · have := ih h
      omega

private theorem compressed_limit {q m e : Nat} {xs : List Mark} {vs : List Nat}
    (h : Matches q m 0 (xs++[⟨1,0⟩]) vs e) :
    ∀ v ∈ vs, v ≤ (q+m)*2^(e-1) := by
  obtain ⟨L,R,f,rfl,first,last⟩ := split_matches h
  cases last with
  | cons cover tail =>
    cases tail
    intro v hv
    rw [List.mem_append] at hv
    rcases hv with earlier | here
    · have total := first.total_bounds.2
      have a := le_sum earlier
      rw [show (⟨1,0⟩ : Mark).bits = 1 by rfl,Nat.add_sub_cancel]
      omega
    · simp only [List.mem_singleton] at here
      subst v
      have b := cover.2.2
      change _ ≤ (2^1-1)*((q+m)*2^f) at b
      rw [show (2:Nat)^1-1=1 by decide,Nat.one_mul] at b
      rw [show (⟨1,0⟩ : Mark).bits = 1 by rfl,Nat.add_sub_cancel]
      exact b

def cutoff : Nat := (q+margin)*2^(hitExponent-1)

private theorem initial_limit : (seed.Q ++ warmOutputs).sum ≤ cutoff := by
  have h := warm_path.emission_bound
  rw [warm_count,anchor_sum] at h
  have p : 2^13 ≤ (2:Nat)^(hitExponent-1) :=
    Nat.pow_le_pow_right (by decide) (by decide +kernel)
  have e : 46+3072*baseSum ≤ (q+margin)*2^13 := by decide +kernel
  rw [raw_sum_append]
  change 46+warmOutputs.sum ≤ cutoff
  exact Nat.le_trans (by omega : 46+warmOutputs.sum ≤ 46+3072*baseSum)
    (Nat.le_trans e (Nat.mul_le_mul_left _ p))

theorem Witness.bounded {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    ∀ v ∈ past, v ≤ cutoff := by
  have m : Matches q margin 0 (expand leadIn) vs hitExponent := w.marks
  obtain ⟨xs,e⟩ := end_mark
  rw [e] at m
  rw [w.prior]
  intro v hv
  rcases List.mem_append.mp hv with early|late
  · exact Nat.le_trans (le_sum early) initial_limit
  · exact compressed_limit m v late

private theorem prev_width (n : Nat) : fib (n+4) ≤ 3*fibB (n-1)+6 := by
  have h : fibB (n+1)+2 = fib (n+4) := B_fib (n+1)
  rcases n with _|_|n
  · decide
  · decide
  have a := fibB_succ_gt n
  have b : fibB (n+2) = fibB (n+1)+fibB n+2 := rfl
  have c : fibB (n+2+1) = fibB (n+2)+fibB (n+1)+2 := rfl
  rw [show n+2-1=n+1 by omega]
  omega

private theorem half_upper {q m e : Nat} (lo : 1 ≤ e)
    (thin : 1900*(q+m) ≤ 2000*q) :
    1900*((q+m)*2^(e-1)) ≤ 1000*(q*2^e) := by
  rcases e with _|k
  · omega
  rw [Nat.add_sub_cancel,Nat.pow_succ,← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ thin)
  exact Nat.le_of_eq (by rw [show (2000:Nat)=1000*2 by decide]; ac_rfl)

private theorem wide {p r n : Nat} (f : 1890*r ≤ 1000*fib (n+4))
    (b : 1900*p ≤ 1000*r) (large : 1000*(n+100) ≤ r) :
    p+n+4+2*1024 ≤ fibB (n-1)+2 := by
  have h := prev_width n
  omega

theorem last_gap : cutoff+hitLevel+4+2*1024 ≤ fibB (hitLevel-1)+2 := by
  apply wide Scale295.fib_bound.1
  · exact half_upper (by decide +kernel) (by decide +kernel)
  · have big : 1000*(hitLevel+100) ≤ q := by decide +kernel
    have pos : 1 ≤ (2:Nat)^hitExponent := Nat.pow_pos (by decide)
    have le := Nat.mul_le_mul_left q pos
    rw [Nat.mul_one] at le
    exact Nat.le_trans big le

theorem Witness.residue {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    residueAt s 1024 :=
  final_residue w.written w.gate w.history w.bounded (by rw [w.level]; exact last_gap)

#print axioms Witness.residue
end Check295.Exact
