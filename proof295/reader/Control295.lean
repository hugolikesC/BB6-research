import reader.Queue295

/-! Exact level widths and the reader's arithmetic state. -/
namespace Bell295
set_option autoImplicit false

def width (n : Nat) := fibB n + 1

def height : Nat → Nat
  | 0 => 5
  | n+1 => height n + width (n+1)

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

theorem B_fib (n : Nat) : fibB n + 2 = fib (n+3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|j
    · rfl
    · rfl
    · have u := ih j (by omega)
      have v := ih (j+1) (by omega)
      change fibB (j+1) + 2 = fib (j+3+1) at v
      rw [fibB, fib]
      omega

theorem height_B (n : Nat) : height n + n = fibB (n+2) + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change height n + n = fibB (n+1+1) + 2 at ih
    rw [height, width,fibB.eq_3 (n+1)]
    omega

theorem height_fib (n : Nat) : height n = fib (n+5) - n := by
  have h := (height_B n).trans (B_fib (n+2))
  change height n + n = fib (n+5) at h
  omega

theorem B_lower (n : Nat) : n ≤ fibB n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n
    · decide
    · rw [fibB]
      omega

theorem B_even (n : Nat) :
    (n % 3 = 0 ∧ fibB n % 2 = 0) ∨ (n % 3 ≠ 0 ∧ fibB n % 2 = 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|_|j
    · decide
    · decide
    · decide
    · have u := ih j (by omega)
      rw [fibB.eq_3 (j+1),fibB.eq_3 j]
      omega

theorem width_parity (n : Nat) :
    (n % 3 = 0 ∧ width n % 2 = 1) ∨ (n % 3 ≠ 0 ∧ width n % 2 = 0) := by
  unfold width
  have := B_even n
  omega

theorem height_lower (n : Nat) : n+5 ≤ height n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [height,width]; omega

theorem height_strict {i j : Nat} (h : i < j) : height i < height j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [height,width]
    by_cases e : i = j
    · subst j; omega
    · have := ih (by omega); omega

theorem height_monotone {i j : Nat} (h : i ≤ j) : height i ≤ height j := by
  by_cases e : i = j
  · subst i; omega
  · exact Nat.le_of_lt (height_strict (by omega))

theorem height_parity (n : Nat) : height n % 2 = (1+n/3)%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [height]
    have := width_parity (n+1)
    omega

/-- State (n,t) is at equality when t=0. Otherwise zero tests remain at
levels n−t+1 through n, with odd widths up to the last, even one. -/
def Ready (n t : Nat) :=
  t+2 ≤ n ∧ t ≤ 2 ∧ (0 < t → width n % 2 = 0) ∧
  (t = 2 → width (n-1) % 2 = 1)

def parity (n t : Nat) := (height n - t) % 2

def delay (m p : Nat) :=
  if (1+m/3)%2 = p then 0 else if m%3 = 2 then 2 else 1

def newBit (n t v : Nat) := (parity n t + v)%2
def waitFor (n t v m : Nat) := delay m (newBit n t v)

/-- Strict upper threshold. Equality at height m selects a later m. -/
def Cross (n t v m : Nat) :=
  n < m ∧ height (m-1) ≤ height n + v + t ∧ height n + v + t < height m

theorem cross_iff {n t v m : Nat} :
    Cross n t v m ↔ n < m ∧ height n + v + t < height m ∧
      ∀ j, n < j → height n + v + t < height j → m ≤ j := by
  constructor
  · rintro ⟨gt,le,hi⟩
    refine ⟨gt,hi,?_⟩
    intro j _ cmp
    by_cases h : m ≤ j
    · exact h
    have bad := height_monotone (by omega : j ≤ m-1)
    omega
  · rintro ⟨gt,hi,first⟩
    refine ⟨gt,?_,hi⟩
    by_cases h : m-1 = n
    · rw [h]; omega
    by_cases bad : height n + v + t < height (m-1)
    · have := first (m-1) (by omega) bad; omega
    · omega

theorem cross_unique {n t v i j : Nat} (a : Cross n t v i) (b : Cross n t v j) : i=j := by
  have ⟨ai,hi,fi⟩ := cross_iff.mp a
  have ⟨aj,hj,fj⟩ := cross_iff.mp b
  exact Nat.le_antisymm (fi _ aj hj) (fj _ ai hi)

theorem cross_exists (n t v : Nat) : ∃ m, Cross n t v m := by
  have finite (k : Nat) (gt : n < k) (hi : height n + v + t < height k) :
      ∃ m, Cross n t v m := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases le : height k ≤ height n + v + t
      · exact ⟨k+1,gt,le,hi⟩
      · have nk : n < k := by
          by_cases h : k ≤ n
          · have := height_monotone h; omega
          · omega
        exact ih nk (by omega)
  have a := height_lower n
  have b := height_lower (height n+v+t)
  exact finite (height n+v+t) (by omega) (by omega)

theorem newBit_eq {n t v : Nat} (h : Ready n t) :
    newBit n t v = (height n + v + t)%2 := by
  have := height_lower n
  have lo := h.1
  unfold newBit parity
  omega

theorem delayed (m p : Nat) (lo : 3 ≤ m) (hp : p < 2) :
    Ready (m+delay m p) (delay m p) ∧ parity (m+delay m p) (delay m p) = p := by
  unfold Ready parity delay
  split
  · simp only [Nat.add_zero,Nat.sub_zero,height_parity]; omega
  · split
    · have u := width_parity (m+2)
      have v := width_parity (m+2-1)
      have e := height_parity (m+2)
      have h := height_lower (m+2)
      omega
    · have u := width_parity (m+1)
      have e := height_parity (m+1)
      have h := height_lower (m+1)
      omega

theorem next_ready {n t v m : Nat} (h : Ready n t) (cross : Cross n t v m) :
    Ready (m+waitFor n t v m) (waitFor n t v m) ∧
      parity (m+waitFor n t v m) (waitFor n t v m) = newBit n t v := by
  have := h.1
  have := cross.1
  exact delayed m _ (by omega) (Nat.mod_lt _ (by omega))

end Bell295
