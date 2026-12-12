import jumps.Reset295

/-!
Exact normal form for a long even run. A chart describes a section of the
key map on [0,6M). A small certificate verifies the whole section, including
its invariance under a pair. The existing low-window theorem then identifies
the full cursor (including its final pending-test count) after any >=20 pairs.
-/

namespace Check295.Jump
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- Binary comparison tree with affine leaves of slope one. -/
inductive Chart where
  | row (r : Nat) (shiftBy : Int) (t : Nat)
  | split (threshold : Int) (left right : Chart)

def Chart.read (x : Int) : Chart → Cursor
  | .row r e t => ⟨r,x+e,t⟩
  | .split z a b => if x < z then a.read x else b.read x

/-- All comparisons in `read` remain unchanged up through displacement w. -/
def stable (x w : Int) : Chart → Bool
  | .row _ _ _ => true
  | .split z a b =>
    if x < z then decide (x+w < z) && stable x w a else stable x w b

theorem read_shift {x w d : Int} {c : Chart}
    (ok : stable x w c = true) (lo : 0 ≤ d) (hi : d ≤ w) :
    c.read (x+d) = shift (c.read x) d := by
  induction c with
  | row r e t =>
    simp only [Chart.read,shift]
    congr 1
    omega
  | split z a b ia ib =>
    simp only [stable,Chart.read] at ok ⊢
    by_cases h : x < z
    · rw [if_pos h,Bool.and_eq_true,decide_eq_true_eq] at ok
      rw [if_pos h,if_pos (show x+d < z by omega)]
      exact ia ok.2
    · rw [if_neg h] at ok
      rw [if_neg h,if_neg (show ¬ x+d < z by omega)]
      exact ib ok

def rotates (c : Chart) (x : Int) : Prop :=
  let s := c.read x
  s.r < 6 ∧ Low s ∧ key s = x ∧ pair 0 s = c.read ((x-3*P)%(6*M))

/-- A slice [x,stop). A slope-one translate through one pair is certified by
`coast`. The image key may not wrap around inside the slice. -/
def slice (c : Chart) (x stop : Int) : Bool :=
  let w := stop-x-1
  let s := c.read x
  let y := (x-3*P)%(6*M)
  let z := coast 1 s w
  stable x w c && stable y w c &&
    decide (s.r < 6 ∧ 0 ≤ s.y ∧ s.y+w < 5*M ∧ key s=x ∧
      y+w < 6*M ∧ w ≤ z.2 ∧ z.1=c.read y)

private theorem modulus_positive : 0 < 6*M := by decide

private theorem translate {x d : Int} (lo : 0 ≤ d) (hi : x%(6*M)+d < 6*M) :
    (x+d)%(6*M) = x%(6*M)+d := by
  have nonneg := Int.emod_nonneg x (Int.ne_of_gt modulus_positive)
  have h : (x+d)%(6*M) = (x%(6*M)+d)%(6*M) := by
    rw [Int.add_emod x d,Int.add_emod (x%(6*M)) d,Int.emod_emod]
  rw [h,Int.emod_eq_of_lt (by omega) hi]

private theorem slice_sound {c : Chart} {x stop z : Int}
    (h : slice c x stop = true) (hx : x ≤ z) (hz : z < stop) (cap : z < 6*M) :
    rotates c z := by
  let d := z-x
  let w := stop-x-1
  let y := (x-3*P)%(6*M)
  let s := c.read x
  have hd : 0 ≤ d := by unfold d; omega
  have hw : d ≤ w := by unfold d w; omega
  simp only [slice,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨left,right⟩,hr,h0,hm,hkey,hrot,hw',eq⟩ := h
  have point : c.read z = shift s d := by
    rw [show z=x+d by unfold d; omega]
    exact read_shift left hd hw
  have h₁ : key (shift s d) = z := by
    have k : (s.y-(s.r:Int)*M)%(6*M) = x := hkey
    change (s.y+d-(s.r:Int)*M)%(6*M) = z
    rw [show s.y+d-(s.r:Int)*M = (s.y-(s.r:Int)*M)+d by omega,
        translate hd (by rw [k]; unfold d; omega),k]
    unfold d
    omega
  have h₂ : (z-3*P)%(6*M) = y+d := by
    change (x-3*P)%(6*M)+w < 6*M at hrot
    rw [show z-3*P = (x-3*P)+d by unfold d; omega,translate hd (by omega)]
  unfold rotates
  rw [point]
  refine ⟨hr,?_,h₁,?_⟩
  · change 0 ≤ (c.read x).y+d ∧ (c.read x).y+d < 5*M
    unfold w at hw
    omega
  · rw [h₂,read_shift right hd hw]
    have ht := (coast_ok 1 s w).2 d hd (Int.le_trans hw hw')
    change pair 0 (shift s d) = shift (coast 1 s w).1 d at ht
    exact ht.trans (congrArg (fun t => shift t d) eq)

def partition (c : Chart) : List Int → Int → Bool
  | [], x => decide (6*M ≤ x)
  | stop::rest, x => slice c x stop && partition c rest stop

def Section (c : Chart) : Prop := ∀ z, 0 ≤ z → z < 6*M → rotates c z

theorem partition_ok {c : Chart} {ends : List Int} (ok : partition c ends 0 = true) :
    Section c := by
  intro z hz cap
  generalize e : (0:Int) = x at ok
  have lo : x ≤ z := e ▸ hz
  clear e hz
  induction ends generalizing x with
  | nil =>
    simp only [partition,decide_eq_true_eq] at ok
    omega
  | cons b bs ih =>
    rw [partition,Bool.and_eq_true] at ok
    by_cases h : z < b
    · exact slice_sound ok.1 lo h cap
    exact ih b ok.2 (by omega)

private theorem key_range (s : Cursor) : 0 ≤ key s ∧ key s < 6*M :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt modulus_positive),Int.emod_lt_of_pos _ modulus_positive⟩

private theorem canonical {c : Chart} (good : Section c) (s : Cursor) :
    rotates c (key s) := good _ (key_range s).1 (key_range s).2

private theorem along {c : Chart} (good : Section c) (n : Nat) (s : Cursor) :
    walk 0 n (c.read (key s)) = c.read (key (walk 0 n s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change walk 0 n (pair 0 (c.read (key s))) = c.read (key (walk 0 n (pair 0 s)))
    rw [(canonical good s).2.2.2,← key_pair,ih]

def jumpEven (c : Chart) (s : Cursor) (n : Nat) : Cursor :=
  c.read ((s.y-(s.r:Int)*M-3*(n:Int)*P)%(6*M))

theorem jumpEven_ok {c : Chart} (good : Section c) (windows : CompleteWindows)
    {s : Cursor} (hr : s.r < 6) (low : Low s) {n : Nat} (long : 20 ≤ n) :
    jumpEven c s n = walk 0 n s := by
  obtain ⟨h,l,k,_⟩ := canonical good s
  have sync : walk 0 20 s = walk 0 20 (c.read (key s)) := by
    rw [(reset_window windows s hr low).2,(reset_window windows _ h l).2,k]
  have eq : walk 0 n s = c.read (key (walk 0 n s)) := by
    rw [← along good n s,show n = 20+(n-20) by omega,walk_add,walk_add,sync]
  rw [eq,key_walk]
  unfold jumpEven key
  have reduce (a b : Int) : (a-b)%(6*M) = (a%(6*M)-b)%(6*M) := by
    rw [Int.sub_emod a b,Int.sub_emod (a%(6*M)) b,Int.emod_emod]
  exact congrArg (fun i => c.read i) (reduce _ _)

end Check295.Jump
