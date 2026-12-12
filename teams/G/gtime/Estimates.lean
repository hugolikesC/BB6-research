import gtime.Prices

/-! Natural-number enclosures for the leading term of a row clock. -/
namespace Bell295.Clock
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The value x differs from k times the reference q by at most d times M. -/
structure Estimate (q M k d x : Nat) : Prop where
  low : k*q ≤ x + d*M
  high : x ≤ k*q + d*M

abbrev Square (q M k d x : Nat) := Estimate (q*q) (M*(q+M)) k d x

namespace Estimate
variable {q M k l a b x y : Nat}

theorem ref (q M : Nat) : Estimate q M 1 0 q := by constructor <;> simp

theorem small (q : Nat) (h : x ≤ a*M) : Estimate q M 0 a x := by
  constructor <;> simp [h]

theorem one (q : Nat) (h : x ≤ M) : Estimate q M 0 1 x :=
  small q (by rwa [Nat.one_mul])

theorem fixed (q x : Nat) (large : 1 ≤ M) : Estimate q M 0 x x :=
  small q (by simpa using Nat.mul_le_mul_left x large)

theorem widen (r : Estimate q M k a x) (h : a ≤ b) : Estimate q M k b x := by
  have m := Nat.mul_le_mul_right M h
  exact ⟨Nat.le_trans r.low (Nat.add_le_add_left m _),
    Nat.le_trans r.high (Nat.add_le_add_left m _)⟩

theorem add (r : Estimate q M k a x) (s : Estimate q M l b y) :
    Estimate q M (k+l) (a+b) (x+y) := by
  obtain ⟨p,t⟩ := r
  obtain ⟨u,v⟩ := s
  constructor <;> simp only [Nat.add_mul] <;> omega

theorem branch (p : Prop) [Decidable p] (r : Estimate q M k a x)
    (s : Estimate q M k b y) : Estimate q M k (a+b) (if p then x else y) := by
  split
  · exact r.widen (Nat.le_add_right _ _)
  · exact s.widen (Nat.le_add_left _ _)

theorem subtract (r : Estimate q M k a x) (s : Estimate q M 0 b y) :
    Estimate q M k (a+b) (x-y) := by
  obtain ⟨p,t⟩ := r
  have v := s.high
  rw [Nat.zero_mul,Nat.zero_add] at v
  constructor <;> simp only [Nat.add_mul] <;> omega

theorem scale (r : Estimate q M k a x) (m : Nat) :
    Estimate q M (m*k) (m*a) (m*x) := by
  have l := Nat.mul_le_mul_left m r.low
  have h := Nat.mul_le_mul_left m r.high
  rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc] at l h
  exact ⟨l,h⟩

theorem plain (r : Estimate q M 0 a x) : x ≤ a*M := by
  simpa using r.high

theorem lift (r : Estimate q M k a x) (big : 1 ≤ M) :
    Square q M 0 (k+a) x := by
  have h : q+M ≤ M*(q+M) := by simpa using Nat.mul_le_mul_right (q+M) big
  apply small
  rw [Nat.add_mul]
  exact Nat.le_trans r.high (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_right q M) h))
    (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_left M q) h)))

private theorem allowance (k b a l q M : Nat) :
    k*q*(b*M) + (a*M*(l*q) + a*M*(b*M)) ≤
      (k*b+a*l+a*b)*(M*(q+M)) := by
  have u : M*q ≤ M*(q+M) := Nat.mul_le_mul_left M (Nat.le_add_right _ _)
  have v : M*M ≤ M*(q+M) := Nat.mul_le_mul_left M (Nat.le_add_left _ _)
  rw [Nat.add_mul,Nat.add_mul,← Nat.add_assoc]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl : k*q*(b*M)=k*b*(M*q))) (Nat.mul_le_mul_left _ u))
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl : a*M*(l*q)=a*l*(M*q))) (Nat.mul_le_mul_left _ u)))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl : a*M*(b*M)=a*b*(M*M))) (Nat.mul_le_mul_left _ v))

theorem times (r : Estimate q M k a x) (s : Estimate q M l b y) :
    Square q M (k*l) (k*b+a*l+a*b) (x*y) := by
  have cost := allowance k b a l q M
  have eq : k*q*(l*q) = k*l*(q*q) := by ac_rfl
  constructor
  · have u := Nat.mul_le_mul_right (l*q) r.low
    have v := Nat.mul_le_mul_left x s.low
    have w := Nat.mul_le_mul_right (b*M) r.high
    rw [eq,Nat.add_mul] at u
    rw [Nat.mul_add] at v
    rw [Nat.add_mul] at w
    omega
  · have h := Nat.mul_le_mul r.high s.high
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,eq] at h
    omega

end Estimate

/-- Scalar and list inputs with independently bounded length. -/
structure ListEstimate (q M k a b : Nat) (A : List Nat) : Prop where
  sum : Estimate q M k a A.sum
  len : Estimate q M 0 b A.length

theorem moment_limit (A : List Nat) : moment A ≤ A.length*A.sum := by
  induction A with
  | nil => simp [moment]
  | cons v A ih =>
    rw [moment,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

namespace ListEstimate
variable {q M k l a b c d v : Nat} {A B : List Nat}

theorem nil (q M : Nat) : ListEstimate q M 0 0 0 [] := by
  constructor <;> constructor <;> simp

theorem cons (s : ListEstimate q M k a b A) (e : Estimate q M l c v)
    (big : 1 ≤ M) : ListEstimate q M (l+k) (c+a) (b+1) (v::A) := by
  constructor
  · rw [List.sum_cons]
    exact e.add s.sum
  · rw [List.length_cons]
    exact s.len.add (Estimate.one _ big)

theorem append (s : ListEstimate q M k a b A) (t : ListEstimate q M l c d B) :
    ListEstimate q M (k+l) (a+c) (b+d) (A++B) := by
  constructor
  · rw [raw_sum_append]
    exact s.sum.add t.sum
  · rw [List.length_append]
    exact s.len.add t.len

theorem snoc (s : ListEstimate q M k a b A) (e : Estimate q M l c v)
    (big : 1 ≤ M) : ListEstimate q M (k+l) (a+c) (b+1) (A++[v]) := by
  constructor
  · rw [raw_sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact s.sum.add e
  · rw [List.length_append,List.length_cons,List.length_nil]
    exact s.len.add (Estimate.one _ big)

theorem rev (s : ListEstimate q M k a b A) : ListEstimate q M k a b A.reverse := by
  constructor
  · rw [revTotal]; exact s.sum
  · rw [List.length_reverse]; exact s.len

theorem moment_cost (s : ListEstimate q M k a b A) :
    Square q M 0 (0*a+b*k+b*a) (moment A) :=
  by
    have t := s.len.times s.sum
    rw [Nat.zero_mul] at t
    exact Estimate.small _ (Nat.le_trans (moment_limit _) t.plain)

end ListEstimate
structure Frame (M n : Nat) : Prop where
  big : 1 ≤ M
  width : ∀ i, i ≤ n+4 → fibB i ≤ M
  time : ∀ i, i ≤ n+2 → climb i ≤ M

end Bell295.Clock
