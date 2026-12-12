import EvenChart

/-!
For an odd run a chart stores a rank in the t field and a corrected
height in the y field. Each pair decreases the rank until the high
residue-4 cycle. The corrected height increases by exactly `drift` on
every step, including all transients. Neither certificate trusts a script.
-/

namespace Check295.Jump
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def drift : Int := 6*M-3*P

private theorem slide {b : Nat} (hb : b=1 ∨ b=2) {s : Cursor} {w d : Int}
    (hd : 0 ≤ d) (hw : d ≤ clip b s.y w) :
    tick b 1 (shift s d) = shift (tick b 1 s) d := by
  have hk := clip_cuts hb hd hw
  simp only [tick,shift,hk]
  congr 1
  omega

def width (s : Cursor) (w : Int) : Int := clip 1 (tick 2 1 s).y (clip 2 s.y w)

private theorem glide {s : Cursor} {w d : Int}
    (hd : 0 ≤ d) (hw : d ≤ width s w) :
    pair 1 (shift s d) = shift (pair 1 s) d := by
  have h : d ≤ clip 2 s.y w := Int.le_trans hw (clip_le _ _ _)
  unfold pair
  rw [slide (Or.inr rfl) hd h,slide (Or.inl rfl) hd hw]

abbrev Atlas := Nat → Chart

def estimate (T : Atlas) (s : Cursor) : Cursor := (T s.r).read s.y

def Next (T : Atlas) (a s : Cursor) : Prop :=
  0 < a.t ∧ ((s.r=4 ∧ 5*M ≤ s.y ∧ s.y=a.y+drift) ∨
  (s.r < 6 ∧ Low s ∧ (estimate T s).t < a.t ∧ (estimate T s).y=a.y+drift))

def test (T : Atlas) (a s : Cursor) (w : Int) : Bool :=
  decide (0 < a.t) && (decide (s.r=4 ∧ 5*M ≤ s.y ∧ s.y=a.y+drift) ||
  (stable s.y w (T s.r) && decide (s.r < 6 ∧ 0 ≤ s.y ∧ s.y+w < 5*M ∧
    (estimate T s).t < a.t ∧ (estimate T s).y=a.y+drift)))

private theorem test_ok {T : Atlas} {a s : Cursor} {w d : Int}
    (ok : test T a s w = true) (lo : 0 ≤ d) (hi : d ≤ w) :
    Next T (shift a d) (shift s d) := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  rcases ok.2 with ⟨r,h,y⟩|⟨st,r,h,l,t,y⟩
  · left
    refine ⟨r,?_,?_⟩
    · change 5*M ≤ s.y+d
      omega
    · change s.y+d = a.y+d+drift
      omega
  · right
    have e : estimate T (shift s d) = shift (estimate T s) d := read_shift st lo hi
    rw [e]
    refine ⟨r,?_,t,?_⟩
    · change 0 ≤ s.y+d ∧ s.y+d < 5*M
      omega
    · change (estimate T s).y+d = a.y+d+drift
      omega

def stepSlice (T : Atlas) (r : Nat) (x stop : Int) : Bool :=
  let w := stop-x-1
  let s : Cursor := ⟨r,x,0⟩
  stable x w (T r) && decide (w ≤ width s w) &&
    test T (estimate T s) (pair 1 s) w

private theorem stepSlice_ok {T : Atlas} {r t : Nat} {x stop z : Int}
    (ok : stepSlice T r x stop = true) (hx : x ≤ z) (hz : z < stop) :
    Next T (estimate T ⟨r,z,t⟩) (pair 1 ⟨r,z,t⟩) := by
  let s : Cursor := ⟨r,x,0⟩
  let d := z-x
  let w := stop-x-1
  have lo : 0 ≤ d := by unfold d; omega
  have hi : d ≤ w := by unfold w d; omega
  simp only [stepSlice,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨st,b⟩,check⟩ := ok
  have eq : z=x+d := by unfold d; omega
  rw [eq]
  change Next T ((T r).read (x+d)) (pair 1 (shift s d))
  rw [read_shift st lo hi,glide lo (Int.le_trans hi b)]
  exact test_ok check lo hi

def cutsValid (T : Atlas) (r : Nat) : List Int → Int → Bool
  | [],x => decide (5*M ≤ x)
  | h::xs,x => stepSlice T r x h && cutsValid T r xs h

def EscapesAt (T : Atlas) (r : Nat) : Prop :=
  ∀ y t, 0 ≤ y → y < 5*M → Next T (estimate T ⟨r,y,t⟩) (pair 1 ⟨r,y,t⟩)

theorem cuts_ok {T : Atlas} {r : Nat} {ends : List Int}
    (ok : cutsValid T r ends 0 = true) : EscapesAt T r := by
  intro y t hy cap
  generalize e : (0:Int) = x at ok
  have lo : x ≤ y := e ▸ hy
  clear e hy
  induction ends generalizing x with
  | nil =>
    simp only [cutsValid,decide_eq_true_eq] at ok
    omega
  | cons b bs ih =>
    rw [cutsValid,Bool.and_eq_true] at ok
    by_cases h : y < b
    · exact stepSlice_ok ok.1 lo h
    exact ih b ok.2 (by omega)

def Escape (T : Atlas) : Prop := ∀ r, r < 6 → EscapesAt T r

private theorem high4 (y : Int) (t : Nat) (bound : 5*M ≤ y) :
    pair 1 ⟨4,y,t⟩ = ⟨4,y+drift,2⟩ := by
  have h : D3+M ≤ 5*M := by decide
  have l : 2*P ≤ 5*M := by decide
  have m : 0 ≤ M := by decide
  have k : cuts 2 y = 1 := by
    unfold cuts
    rw [if_neg (by decide : ¬ 2=1),if_pos rfl,if_neg (by omega),if_neg (by omega)]
  have i : tick 2 1 ⟨4,y,t⟩ = ⟨4,y+3*M-2*P,2⟩ := by
    unfold tick
    dsimp only
    rw [k]
    rfl
  have k' : cuts 1 (y+3*M-2*P) = 1 := by
    unfold cuts
    rw [if_pos rfl,if_neg (by omega)]
  have j : tick 1 1 ⟨4,y+3*M-2*P,2⟩ = ⟨4,y+3*M-2*P+3*M-P,2⟩ := by
    unfold tick
    dsimp only
    rw [k']
    rfl
  rw [pair,i,j]
  congr 1
  unfold drift
  omega

private theorem highContinue (u : Cursor) (hr : u.r=4) (h : 5*M ≤ u.y)
    (n : Nat) (pos : 0 < n) :
    walk 1 n u = ⟨4,u.y+(n:Int)*drift,2⟩ := by
  rcases u with ⟨r,y,t⟩
  change r=4 at hr
  subst r
  change 5*M ≤ y at h
  induction n generalizing y t with
  | zero => omega
  | succ n ih =>
    rw [walk,high4 y t h]
    cases n with
    | zero =>
      simp only [walk,Int.natCast_succ,Int.natCast_zero,Int.zero_add,Int.one_mul]
    | succ n =>
      have hd : 0 ≤ drift := by decide
      rw [ih (by omega) (y+drift) 2 (by omega)]
      simp only [Int.natCast_succ,Int.add_mul,Int.one_mul]
      congr 1
      omega

def jumpOdd (T : Atlas) (s : Cursor) (n : Nat) : Cursor :=
  ⟨4,(estimate T s).y+(n:Int)*drift,2⟩

theorem jumpOdd_ok {T : Atlas} (good : Escape T)
    {s : Cursor} (hr : s.r < 6) (low : Low s)
    {n : Nat} (long : (estimate T s).t < n) : jumpOdd T s n = walk 1 n s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have z : Next T (estimate T s) (pair 1 s) := good _ hr _ _ low.1 low.2
    rw [walk]
    obtain ⟨pos,branch⟩ := z
    rcases branch with ⟨r,h,e⟩|⟨r,h,t,e⟩
    · rw [highContinue _ r h n (by omega),e]
      simp only [jumpOdd,Int.natCast_succ,Int.add_mul,Int.one_mul]
      congr 1
      omega
    · rw [← ih r h (by omega)]
      simp only [jumpOdd,e,Int.natCast_succ,Int.add_mul,Int.one_mul]
      congr 1
      omega

end Check295.Jump
