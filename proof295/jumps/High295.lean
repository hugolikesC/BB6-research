import jumps.Map295

/-!
A run whose pairs all begin at y ≥ 5M has a particularly simple map.
Its level residue enters one of four cycles. The guard of each complete
period checks the smallest pair-start offset inside that period. For a
negative drift we limit the number of periods using the final period start.
-/
namespace Check295
open Bell295
set_option autoImplicit false

private def periods (y need delta : Int) (budget : Nat) :=
  if y<need then 0
  else if delta<0 then min budget (((y-need)/(-delta)).toNat+1)
  else budget

private theorem periods_le (y need delta : Int) (budget : Nat) :
    periods y need delta budget ≤ budget := by
  unfold periods
  split
  · exact Nat.zero_le _
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

private theorem periods_safe (y need delta : Int) (budget i : Nat)
    (hi : i < periods y need delta budget) : need ≤ y+(i:Int)*delta := by
  unfold periods at hi
  split at hi
  · omega
  split at hi
  next h =>
    have pos : 0 < -delta := by omega
    have nonneg := Int.ediv_nonneg (show 0 ≤ y-need by omega) (show 0 ≤ -delta by omega)
    have le : i ≤ ((y-need)/(-delta)).toNat := by omega
    have bound := (Int.le_ediv_iff_mul_le pos).mp ((Int.le_toNat nonneg).mp le)
    rw [Int.mul_neg] at bound
    omega
  next h =>
    have := Int.mul_nonneg (show 0 ≤ (i:Int) by omega) (show 0 ≤ delta by omega)
    omega

private def moved (s : Cursor) (delta : Int) (z k : Nat) : Cursor :=
  if k=0 then s else ⟨s.r,s.y+(k:Int)*delta,z⟩

private def leap (len : Nat) (delta need : Int) (z cnt : Nat) (s : Cursor) :
    Nat × Cursor :=
  let reps := periods s.y need delta (cnt/len)
  (reps*len,moved s delta z reps)

private def Cycle (u r len : Nat) (delta need : Int) (z : Nat) : Prop :=
  ∀ (y : Int) (t : Nat), need ≤ y →
    walk u len ⟨r,y,t⟩ = ⟨r,y+delta,z⟩

private theorem splice (u a b : Nat) (s : Cursor) :
    walk u (a+b) s = walk u b (walk u a s) := by
  induction a generalizing s with
  | zero => simp only [Nat.zero_add,walk]
  | succ a ih => rw [Nat.succ_add,walk,walk,ih]

private theorem walk_cycles {u len z : Nat} {delta need : Int} {s : Cursor}
    (h : Cycle u s.r len delta need z) (k : Nat)
    (safe : ∀ i, i<k → need ≤ s.y+(i:Int)*delta) :
    walk u (k*len) s = moved s delta z k := by
  induction k with
  | zero => simp [moved,walk]
  | succ k ih =>
    rw [Nat.succ_mul,splice,ih (fun i hi => safe i (by omega))]
    have end_ok := safe k (by omega)
    have as_triplet : moved s delta z k =
        ⟨s.r,s.y+(k:Int)*delta,(moved s delta z k).t⟩ := by
      unfold moved
      split
      next e => subst k; simp
      · rfl
    rw [as_triplet,h _ _ end_ok]
    simp [moved,Int.add_mul,Int.add_assoc]

private def HighSpec (u : Nat) (s : Cursor) (cnt : Nat) (p : Nat × Cursor) : Prop :=
  p.1 ≤ cnt ∧ p.2 = walk u p.1 s

private theorem leap_spec {u len z : Nat} {delta need : Int} {s : Cursor} {cnt : Nat}
    (pos : 0<len) (h : Cycle u s.r len delta need z) :
    HighSpec u s cnt (leap len delta need z cnt s) := by
  constructor
  · exact (Nat.le_div_iff_mul_le pos).mp (periods_le _ _ _ _)
  · exact (walk_cycles h _ (periods_safe _ _ _ _)).symm

private theorem skip_none {u : Nat} {s : Cursor} {cnt : Nat} :
    HighSpec u s cnt (0,s) := ⟨Nat.zero_le _,rfl⟩

private def fastRow (u r : Nat) : Nat × Nat × Nat :=
  let i := r+1+3*u
  let d := tax (i%6)
  let j := (i+d)%6+1+3*u
  let d' := tax (j%6)
  ((j+d')%6,2+d+d',d')

private theorem fast_pair (u r : Nat) (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair u ⟨r,y,t⟩ =
      ⟨(fastRow u r).1,y+((fastRow u r).2.1:Int)*M-3*P,(fastRow u r).2.2⟩ := by
  have a : D3+M ≤ 5*M := by decide
  have b : 2*P ≤ 5*M := by decide
  have pos : 0 ≤ M := by decide
  have k₁ : cuts 2 y = 1 := by
    unfold cuts
    rw [if_neg (by decide : ¬ 2=1), if_pos rfl,
        if_neg (by omega),if_neg (by omega)]
  have c₁ : ((1:Nat):Int)=1 := rfl
  have c₂ : ((2:Nat):Int)=2 := rfl
  have k₂ (d : Nat) : cuts 1 (y+(↑(1+d):Int)*M-((2:Nat):Int)*P) = 1 := by
    have nonneg := Int.mul_nonneg (show 0 ≤ (d:Int) by omega) pos
    rw [Int.ofNat_add,c₁,c₂,Int.add_mul,Int.one_mul]
    unfold cuts
    rw [if_pos rfl,if_neg (by omega)]
  unfold pair tick fastRow
  dsimp only
  rw [k₁,k₂]
  congr 1
  simp only [Int.ofNat_add,c₁,c₂,Int.add_mul,Int.one_mul]
  omega

-- The eight pair states which start a complete period.
private theorem fast01 (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair 0 ⟨1,y,t⟩ = ⟨5,y+4*M-3*P,0⟩ := by
  have e := fast_pair 0 1 y t h
  rw [show fastRow 0 1 = (5,4,0) by decide] at e
  exact e

private theorem fast04 (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair 0 ⟨4,y,t⟩ = ⟨1,y+3*M-3*P,1⟩ := by
  have e := fast_pair 0 4 y t h
  rw [show fastRow 0 4 = (1,3,1) by decide] at e
  exact e

private theorem fast05 (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair 0 ⟨5,y,t⟩ = ⟨4,y+5*M-3*P,2⟩ := by
  have e := fast_pair 0 5 y t h
  rw [show fastRow 0 5 = (4,5,2) by decide] at e
  exact e

private theorem fast11 (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair 1 ⟨1,y,t⟩ = ⟨3,y+2*M-3*P,0⟩ := by
  have e := fast_pair 1 1 y t h
  rw [show fastRow 1 1 = (3,2,0) by decide] at e
  exact e

private theorem fast12 (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair 1 ⟨2,y,t⟩ = ⟨5,y+3*M-3*P,0⟩ := by
  have e := fast_pair 1 2 y t h
  rw [show fastRow 1 2 = (5,3,0) by decide] at e
  exact e

private theorem fast13 (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair 1 ⟨3,y,t⟩ = ⟨1,y+4*M-3*P,1⟩ := by
  have e := fast_pair 1 3 y t h
  rw [show fastRow 1 3 = (1,4,1) by decide] at e
  exact e

private theorem fast14 (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair 1 ⟨4,y,t⟩ = ⟨4,y+6*M-3*P,2⟩ := by
  have e := fast_pair 1 4 y t h
  rw [show fastRow 1 4 = (4,6,2) by decide] at e
  exact e

private theorem fast15 (y : Int) (t : Nat) (h : 5*M ≤ y) :
    pair 1 ⟨5,y,t⟩ = ⟨2,y+3*M-3*P,1⟩ := by
  have e := fast_pair 1 5 y t h
  rw [show fastRow 1 5 = (2,3,1) by decide] at e
  exact e

private theorem slope_low : 4*M ≤ 3*P := by decide
private theorem slope_high : 3*P ≤ 5*M := by decide
private theorem slope_pos : 0 ≤ M := by decide

private theorem cycle01 : Cycle 0 1 3 (12*M-9*P) (5*M-(4*M-3*P)) 1 := by
  intro y t hy
  have lo := slope_low
  have pos := slope_pos
  have hi := slope_high
  rw [walk, fast01 _ _ (by omega),
      walk, fast05 _ _ (by omega),
      walk, fast04 _ _ (by omega), walk]
  congr 1
  omega

private theorem cycle04 : Cycle 0 4 3 (12*M-9*P) (5*M-(7*M-6*P)) 2 := by
  intro y t hy
  have lo := slope_low
  have pos := slope_pos
  have hi := slope_high
  rw [walk, fast04 _ _ (by omega),
      walk, fast01 _ _ (by omega),
      walk, fast05 _ _ (by omega), walk]
  congr 1
  omega

private theorem cycle05 : Cycle 0 5 3 (12*M-9*P) (5*M-(8*M-6*P)) 0 := by
  intro y t hy
  have lo := slope_low
  have pos := slope_pos
  have hi := slope_high
  rw [walk, fast05 _ _ (by omega),
      walk, fast04 _ _ (by omega),
      walk, fast01 _ _ (by omega), walk]
  congr 1
  omega

private theorem cycle11 : Cycle 1 1 2 (6*M-6*P) (5*M-(2*M-3*P)) 1 := by
  intro y t hy
  have lo := slope_low
  have pos := slope_pos
  rw [walk, fast11 _ _ (by omega),
      walk, fast13 _ _ (by omega), walk]
  congr 1
  omega

private theorem cycle12 : Cycle 1 2 2 (6*M-6*P) (5*M-(3*M-3*P)) 1 := by
  intro y t hy
  have lo := slope_low
  have pos := slope_pos
  rw [walk, fast12 _ _ (by omega),
      walk, fast15 _ _ (by omega), walk]
  congr 1
  omega

private theorem cycle13 : Cycle 1 3 2 (6*M-6*P) (5*M-(4*M-3*P)) 0 := by
  intro y t hy
  have lo := slope_low
  have pos := slope_pos
  rw [walk, fast13 _ _ (by omega),
      walk, fast11 _ _ (by omega), walk]
  congr 1
  omega

private theorem cycle14 : Cycle 1 4 1 (6*M-3*P) (5*M) 2 := by
  intro y t hy
  rw [walk, fast14 _ _ (by omega), walk]
  congr 1
  omega

private theorem cycle15 : Cycle 1 5 2 (6*M-6*P) (5*M-(3*M-3*P)) 0 := by
  intro y t hy
  have lo := slope_low
  have pos := slope_pos
  rw [walk, fast15 _ _ (by omega),
      walk, fast12 _ _ (by omega), walk]
  congr 1
  omega

/-- Skip only whole cycles that stay in the high region. The second component
includes the actual final t, so any following mark may be evaluated directly. -/
def high (u : Nat) (s : Cursor) (cnt : Nat) : Nat × Cursor :=
  if s.y < 5*M then (0,s)
  else if u=0 then
    if s.r=1 then leap 3 (12*M-9*P) (5*M-(4*M-3*P)) 1 cnt s
    else if s.r=4 then leap 3 (12*M-9*P) (5*M-(7*M-6*P)) 2 cnt s
    else if s.r=5 then leap 3 (12*M-9*P) (5*M-(8*M-6*P)) 0 cnt s
    else (0,s)
  else if u=1 then
    if s.r=1 then leap 2 (6*M-6*P) (5*M-(2*M-3*P)) 1 cnt s
    else if s.r=2 then leap 2 (6*M-6*P) (5*M-(3*M-3*P)) 1 cnt s
    else if s.r=3 then leap 2 (6*M-6*P) (5*M-(4*M-3*P)) 0 cnt s
    else if s.r=4 then leap 1 (6*M-3*P) (5*M) 2 cnt s
    else if s.r=5 then leap 2 (6*M-6*P) (5*M-(3*M-3*P)) 0 cnt s
    else (0,s)
  else (0,s)

private theorem high_spec (u : Nat) (s : Cursor) (cnt : Nat) :
    HighSpec u s cnt (high u s cnt) := by
  unfold high
  split
  · exact skip_none
  split
  next hu =>
    subst u
    split
    next hr => exact leap_spec (by decide) (by rw [hr]; exact cycle01)
    split
    next hr => exact leap_spec (by decide) (by rw [hr]; exact cycle04)
    split
    next hr => exact leap_spec (by decide) (by rw [hr]; exact cycle05)
    exact skip_none
  split
  next hu =>
    subst u
    split
    next hr => exact leap_spec (by decide) (by rw [hr]; exact cycle11)
    split
    next hr => exact leap_spec (by decide) (by rw [hr]; exact cycle12)
    split
    next hr => exact leap_spec (by decide) (by rw [hr]; exact cycle13)
    split
    next hr => exact leap_spec (by decide) (by rw [hr]; exact cycle14)
    split
    next hr => exact leap_spec (by decide) (by rw [hr]; exact cycle15)
    exact skip_none
  exact skip_none

theorem high_le (u : Nat) (s : Cursor) (cnt : Nat) : (high u s cnt).1 ≤ cnt :=
  (high_spec u s cnt).1

theorem high_correct (u : Nat) (s : Cursor) (cnt : Nat) :
    (high u s cnt).2 = walk u (high u s cnt).1 s :=
  (high_spec u s cnt).2

#print axioms high_le
#print axioms high_correct

end Check295

