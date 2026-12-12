import Raw295

/-! Counting ones directly on the two infinite bit streams. An exact
count means that all sufficiently long finite prefixes have that count. -/
namespace Bell295.Scoring
set_option autoImplicit false
set_option maxHeartbeats 500000

def wt : Bool → Nat
  | false => 0
  | true => 1

def prefixCount : Nat → Bits → Nat
  | 0, _ => 0
  | k+1, x => wt (x 0) + prefixCount k (drop1 x)

def Counts (x : Bits) (n : Nat) : Prop :=
  ∃ k, ∀ m, k ≤ m → prefixCount m x = n

theorem Counts.unique {x : Bits} {n m : Nat} (h : Counts x n) (g : Counts x m) :
    n=m := by
  obtain ⟨i,u⟩ := h
  obtain ⟨j,v⟩ := g
  exact (u (i+j) (by omega)).symm.trans (v (i+j) (by omega))

theorem empty : Counts black 0 := by
  refine ⟨0,?_⟩
  intro m _
  induction m with
  | zero => rfl
  | succ m ih => exact (Nat.zero_add (prefixCount m black)).trans (ih (Nat.zero_le _))

theorem Counts.bit {x : Bits} {n : Nat} (h : Counts x n) (b : Bool) :
    Counts (push b x) (wt b+n) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+1,?_⟩
  intro m hm
  cases m with
  | zero => omega
  | succ m => exact congrArg (wt b + ·) (h m (by omega))

theorem Counts.rest {x : Bits} {n : Nat} (h : Counts x n) :
    ∃ m, Counts (drop1 x) m ∧ n = wt (x 0)+m := by
  obtain ⟨k,h⟩ := h
  have p (i : Nat) (hi : k ≤ i) : wt (x 0) + prefixCount i (drop1 x) = n :=
    h (i+1) (by omega)
  have hk := p k (Nat.le_refl _)
  refine ⟨n - wt (x 0), ⟨k,?_⟩,by omega⟩
  intro i hi
  have z := p i hi
  omega

theorem Counts.run {x : Bits} {n : Nat} (h : Counts x n) (b : Bool) (m : Nat) :
    Counts (many b m x) (m * wt b+n) := by
  induction m with
  | zero => simpa [many] using h
  | succ m ih =>
    rw [many,Nat.succ_mul]
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih.bit b

def Score (c : Conf) (n : Nat) : Prop :=
  ∃ l r, Counts c.left l ∧ Counts c.right r ∧ n = l + r + wt c.here

theorem Score.unique {c : Conf} {n m : Nat} (h : Score c n) (g : Score c m) :
    n=m := by
  obtain ⟨l,r,hl,hr,rfl⟩ := h
  obtain ⟨p,q,hp,hq,rfl⟩ := g
  rw [hl.unique hp,hr.unique hq]

theorem Score.next {c d : Conf} {s : Nat} (score : Score c s)
    (step : tm c = some d) : ∃ s', Score d s' ∧ s' ≤ s+1 := by
  obtain ⟨l,r,hl,hr,rfl⟩ := score
  unfold tm at step
  split at step
  · contradiction
  · cases step
    obtain ⟨p,hp,eq⟩ := hl.rest
    rename_i w q _
    have le : wt w ≤ 1 := by cases w <;> decide
    exact ⟨_,⟨_,_,hp,hr.bit w,rfl⟩,by dsimp; omega⟩
  · cases step
    obtain ⟨p,hp,eq⟩ := hr.rest
    rename_i w q _
    have le : wt w ≤ 1 := by cases w <;> decide
    exact ⟨_,⟨_,_,hl.bit w,hp,rfl⟩,by dsimp; omega⟩

theorem path_bound {c d : Conf} {t n m : Nat}
    (h : ReachesIn tm t c d) (a : Score c n) (b : Score d m) : m ≤ n+t := by
  induction t generalizing c n with
  | zero =>
    change some c = some d at h
    cases h
    exact Nat.le_of_eq (b.unique a)
  | succ t ih =>
    change (tm c).bind (run tm t) = some d at h
    cases s : tm c with
    | none => rw [s] at h; contradiction
    | some u =>
      rw [s] at h
      obtain ⟨p,hp,le⟩ := a.next s
      have hm := ih (c := u) (n := p) h hp
      omega

theorem score_le_time {d : Conf} {t m : Nat}
    (h : ReachesIn tm t blank d) (b : Score d m) : m ≤ t := by
  have h0 : Score blank 0 := ⟨0,0,empty,empty,rfl⟩
  simpa using path_bound h h0 b

end Bell295.Scoring
