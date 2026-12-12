import Log295
namespace Check295.Arith

def pair : Nat → Nat × Nat
 | 0 => (0,1)
 | n+1 =>
    let p := pair n
    (p.2, p.1+p.2)

def fib (i : Nat) := (pair i).1

theorem recur (i : Nat) : fib (i+2)=fib i + fib (i+1) := rfl

theorem mono (i : Nat) : fib i ≤ fib (i+1) := by
  cases i with
  | zero => decide
  | succ n => rw [recur]; omega

theorem mono' (i j : Nat) : fib i ≤ fib (i+j) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans ih (mono _)

def series (u j i : Nat) : Nat :=
  if j=0 then fib (u+i)
  else fib (u+i+j) - fib (u+i)

theorem series_rec (u j i : Nat) :
    series u j (i+2) = series u j i + series u j (i+1) := by
  unfold series
  rw [← Nat.add_assoc, ← Nat.add_assoc, recur]
  split
  · rfl
  next =>
    rw [show u+i+2+j = u+i+j+2 by omega, recur,
        show u+i+1+j = u+i+j+1 by omega]
    have h := mono' (u+i) j
    have k := mono' (u+i+1) j
    rw [show u+i+1+j = u+i+j+1 by omega] at k
    omega

theorem square_sum (b r d i : Nat) :
    b*r^i * (d*d + r*d) =
    (b*r^i)*d*d + (b*r^(i+1))*d := by
  rw [Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc b, ← Nat.mul_assoc,
      ← Nat.mul_assoc]

theorem growth_low (f : Nat → Nat) (r d : Nat)
    (hrec : ∀ i, f (i+2) = f i + f (i+1))
    (hr : r*r ≤ d*d+r*d) (h1 : f 0*r ≤ f 1*d) :
    ∀ i, f 0*r^i ≤ f i*d^i := by
  have both (i : Nat) : f 0*r^i ≤ f i*d^i ∧ f 0*r^(i+1) ≤ f (i+1)*d^(i+1) := by
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show i.succ+1 = i+2 by rfl, hrec, Nat.pow_add r, Nat.pow_two,
        ← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ hr)
      rw [square_sum, Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.pow_succ d (i+1), Nat.pow_succ d i, ← Nat.mul_assoc (f i) _ d, ← Nat.mul_assoc (f i) _ d]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih.1)
      · rw [Nat.pow_succ d (i+1), ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ih.2
  intro i
  exact (both i).1

theorem growth_high (f : Nat → Nat) (r d : Nat)
    (hrec : ∀ i, f (i+2) = f i + f (i+1))
    (hr : d*d+r*d ≤ r*r) (h1 : f 1*d ≤ f 0*r) :
    ∀ i, f i*d^i ≤ f 0*r^i := by
  have both (i : Nat) : f i*d^i ≤ f 0*r^i ∧ f (i+1)*d^(i+1) ≤ f 0*r^(i+1) := by
    induction i with
    | zero => simpa using h1
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show i.succ+1 = i+2 by rfl, hrec, Nat.pow_add r, Nat.pow_two,
        ← Nat.mul_assoc]
      apply Nat.le_trans _ (Nat.mul_le_mul_left _ hr)
      rw [square_sum, Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.pow_succ d (i+1), Nat.pow_succ d i, ← Nat.mul_assoc (f i) _ d, ← Nat.mul_assoc (f i) _ d]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih.1)
      · rw [Nat.pow_succ d (i+1), ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ ih.2
  intro i
  exact (both i).1

theorem fit_mul {a b c d p l u m v : Nat} (ha : Fits a b p l u)
    (hc : Fits c d p m v) : Fits (a*c) (b*d) p (l+m) (u+v) := by
  unfold Fits
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_pow, Nat.mul_pow,
      Nat.mul_mul_mul_comm (2^l), Nat.mul_mul_mul_comm (2^u)]
  exact ⟨Nat.mul_le_mul ha.1 hc.1,Nat.mul_le_mul ha.2 hc.2⟩

theorem fit_growth (f : Nat → Nat) (r s d p l u m i : Nat)
    (hp : 0<d)
    (hrec : ∀ j, f (j+2) = f j + f (j+1))
    (hlo : r*r ≤ d*d+r*d) (hhi : d*d+s*d ≤ s*s)
    (h1 : f 0*r ≤ f 1*d) (h2 : f 1*d ≤ f 0*s)
    (h0 : Fits (f 0) 1 p l u)
    (hr : Fits r d p m (m+1)) (hs : Fits s d p m (m+1)) :
    Fits (f i) 1 p (l+m*i) (u+(m+1)*i) := by
  unfold Fits at *
  simp only [Nat.one_pow, Nat.mul_one] at *
  constructor
  · have hg := Nat.pow_le_pow_left (growth_low f r d hrec hlo h1 i) p
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul r, ← Nat.pow_mul d, Nat.mul_comm i p,
        Nat.pow_mul r, Nat.pow_mul d] at hg
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=i) (Nat.pow_pos (n:=p) hp))
    apply Nat.le_trans _ hg
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_assoc, ← Nat.mul_pow]
    exact Nat.mul_le_mul h0.1 (Nat.pow_le_pow_left hr.1 _)
  · have hg := Nat.pow_le_pow_left (growth_high f s d hrec hhi h2 i) p
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul s, ← Nat.pow_mul d, Nat.mul_comm i p,
        Nat.pow_mul s, Nat.pow_mul d] at hg
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=i) (Nat.pow_pos (n:=p) hp))
    apply Nat.le_trans hg
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_assoc, ← Nat.mul_pow]
    exact Nat.mul_le_mul h0.2 (Nat.pow_le_pow_left hs.2 _)

theorem modest (p : Nat) (hp : 0<p) : (2*p+1)^p ≤ 2*(2*p)^p := by
  have aux (r i : Nat) (hi : i ≤ r) : (r+1)^i * (r-i) ≤ r^i*r := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he : r-i=(r-(i+1))+1 := by omega
      have hl : (r+1)*(r-(i+1)) ≤ (r-i)*r := by
        rw [he,Nat.add_mul,Nat.add_mul,Nat.mul_comm r]
        omega
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ hl)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (ih (by omega))
  have h:=aux (2*p) p (by omega)
  rw [show 2*p-p=p by omega, ← Nat.mul_assoc ((2*p)^p) 2 p,
      Nat.mul_comm _ 2] at h
  exact Nat.le_of_mul_le_mul_right h hp

theorem buffer {x y p w : Nat} (hp : 0<p)
    (hg : 2*y^p < x^p) (hw : 2*p*w ≤ y ∨ (2*p+1)*w ≤ x) :
    y+w < x := by
  apply Nat.lt_of_not_ge
  intro h
  have hy : 2*p*w ≤ y := by rw [Nat.add_mul] at hw; omega
  have hs : x*(2*p) ≤ y*(2*p+1) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
    rw [Nat.add_mul, Nat.mul_comm w, Nat.mul_add]
    omega
  have hv := Nat.pow_le_pow_left hs p
  rw [Nat.mul_pow x (2*p), Nat.mul_pow y (2*p+1)] at hv
  have he := Nat.le_trans hv (Nat.mul_le_mul_left _ (modest p hp))
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2] at he
  exact Nat.not_le_of_gt hg (Nat.le_of_mul_le_mul_right he (Nat.pow_pos (by omega)))

theorem compare {x y p l u m v w : Nat} (hp : 0<p) (hx : Fits x 1 p l u)
    (hy : Fits y 1 p m v) (h : v+2 ≤ l)
    (hw : 2*p*w ≤ y ∨ (2*p+1)*w ≤ x) :
    y+w < x := by
  unfold Fits at hx hy
  simp only [Nat.one_pow, Nat.mul_one] at hx hy
  apply buffer hp _ hw
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hy.2)
  apply Nat.lt_of_lt_of_le _ hx.1
  rw [Nat.mul_comm, ← Nat.pow_succ]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)
end Check295.Arith
