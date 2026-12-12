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
set_option maxRecDepth 10000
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

private theorem initial_bound {a b e : Nat} {early warm : List Nat}
    (hs : early.sum = 46) (below : warm.sum ≤ 3072*a)
    (tight : 46+3072*a ≤ b*2^13) (big : 13 ≤ e-1) :
    (early ++ warm).sum ≤ b*2^(e-1) := by
  rw [raw_sum_append,hs]
  have p : 2^13 ≤ (2:Nat)^(e-1) := Nat.pow_le_pow_right (by decide) big
  exact Nat.le_trans (Nat.add_le_add_left below 46)
    (Nat.le_trans tight (Nat.mul_le_mul_left _ p))

private theorem packet_bound {a b e : Nat} {bs : List Batch}
    {early vs : List Nat}
    (small : EndsSmall bs) (first : early.sum ≤ (a+b)*2^(e-1))
    (m : Matches a b 0 (expand bs) vs e) :
    ∀ v ∈ early ++ vs, v ≤ (a+b)*2^(e-1) := by
  obtain ⟨xs,end_eq⟩ := small
  rw [end_eq] at m
  intro v hv
  rcases List.mem_append.mp hv with old|late
  · exact Nat.le_trans (le_sum old) first
  · exact compressed_limit m v late

private theorem prev_width (n : Nat) : fib (n+4) ≤ 3*fibB (n-1)+6 := by
  rcases n with _|_|n
  · decide
  · decide
  change fib (n+2+4) ≤ 3*fibB (n+1)+6
  rw [show n+2+4=n+3+3 by omega,←B_fib]
  change fibB (n+3)+2 ≤ 3*fibB (n+1)+6
  have a := fibB_succ_gt n
  have b : fibB (n+2) = fibB (n+1)+fibB n+2 := rfl
  have c : fibB (n+3) = fibB (n+2)+fibB (n+1)+2 := rfl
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

private theorem large_scale {a b e n : Nat}
    (h : 1890*(a*2^e) ≤ 1000*fib (n+4))
    (lo : 1 ≤ e) (thin : 1900*(a+b) ≤ 2000*a)
    (big : 1000*(n+100) ≤ a) :
    (a+b)*2^(e-1)+n+4+2*1024 ≤ fibB (n-1)+2 := by
  have pos : 1 ≤ (2:Nat)^e := Nat.pow_pos (by decide)
  have le := Nat.mul_le_mul_left a pos
  rw [Nat.mul_one] at le
  exact wide h (half_upper lo thin) (Nat.le_trans big le)

private theorem close {a b e n : Nat} {s : Queue} {bs : List Batch}
    {warm E past vs : List Nat}
    (path : Writes seed E s) (gate : Gate s) (hist : seed.Q ++ E = past ++ s.Q)
    (level : s.n = n) (prior : past = seed.Q ++ warm ++ vs)
    (marks : Matches a b 0 (expand bs) vs e)
    (end_small : EndsSmall bs) (sum : warm.sum ≤ 3072*a)
    (tight : 46+3072*a ≤ (a+b)*2^13) (enough : 13 ≤ e-1)
    (above : 1890*(a*2^e) ≤ 1000*fib (n+4))
    (thin : 1900*(a+b) ≤ 2000*a) (big : 1000*(n+100) ≤ a) :
    residueAt s 1024 := by
  have first := initial_bound (early:=seed.Q) rfl sum tight enough
  have all := packet_bound end_small first marks
  have gap := large_scale above (by omega) thin big
  rw [← prior] at all
  rw [← level] at gap
  exact final_residue path gate hist all gap

theorem Witness.residue {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    residueAt s 1024 := by
  have early := warm_path.emission_bound
  rw [warm_count,anchor_sum] at early
  have a : baseSum = q := by decide +kernel
  have m := w.marks
  rw [a] at m early
  exact close (a:=q) (b:=margin) (e:=hitExponent) (n:=hitLevel)
    (warm:=warmOutputs) (bs:=leadIn) (vs:=vs)
    w.written w.gate w.history w.level w.prior m end_mark early
    (by decide +kernel) (by decide +kernel) Scale295.fib_bound.1
    (by decide +kernel) (by decide +kernel)

#print axioms Witness.residue
private theorem spare_gap {a b e n : Nat}
    (h : 1890*(a*2^e) ≤ 1000*fib (n+4))
    (lo : 1 ≤ e) (thin : 1900*(a+b) ≤ 2000*a)
    (big : 1000*(n+100) ≤ a) (base : 32*2^4598 ≤ a) :
    (a+b)*2^(e-1)+n+4+2*2^(e+4598) ≤ fibB (n-1)+2 := by
  have u := half_upper lo thin
  have v := prev_width n
  have pos : 1 ≤ (2:Nat)^e := Nat.pow_pos (by decide)
  have scale := Nat.mul_le_mul_left a pos
  rw [Nat.mul_one] at scale
  have extra : 32*(2:Nat)^(e+4598) ≤ a*2^e := by
    rw [Nat.add_comm e 4598,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ base
  omega

theorem Witness.spare {s : Queue} {E past vs : List Nat} (w : Witness s E past vs) :
    ∃ P : Nat, (∀ v ∈ past, v ≤ P) ∧
      P+s.n+4+2*2^(hitExponent+4598) ≤ fibB (s.n-1)+2 := by
  have early := warm_path.emission_bound
  rw [warm_count,anchor_sum] at early
  have a : baseSum = q := by decide +kernel
  have m := w.marks
  rw [a] at m early
  have first := initial_bound (early:=seed.Q) (a:=q) (b:=q+margin) (e:=hitExponent)
    rfl early (by decide +kernel) (by decide +kernel)
  have all := packet_bound end_mark first m
  rw [← w.prior] at all
  refine ⟨_,all,?_⟩
  rw [w.level]
  exact spare_gap Scale295.fib_bound.1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#print axioms Witness.spare
end Check295.Exact
