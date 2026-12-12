import jumps.Map295

/-!
Integer strips on which a fixed finite computation is a translation.
For a cursor c and a width w, all offsets 0, ..., w are included.
Only even pairs are considered here.
-/
namespace Check295
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 4096

theorem walk_add (u n k : Nat) (s : Cursor) :
    walk u (n+k) s = walk u k (walk u n s) := by
  induction n generalizing s with
  | zero => simp [walk]
  | succ n ih =>
    rw [Nat.succ_add,walk,walk]
    exact ih _

theorem walk_extra (u n : Nat) (r t t' : Nat) (y : Int) :
    walk u (n+1) ⟨r,y,t⟩ = walk u (n+1) ⟨r,y,t'⟩ := by
  rw [walk,walk]
  rfl

def shift (c : Cursor) (d : Int) : Cursor := ⟨c.r,c.y+d,c.t⟩

private def least (a b : Int) : Int := if a ≤ b then a else b
private theorem le_least {a b c : Int} : a ≤ least b c ↔ a ≤ b ∧ a ≤ c := by
  unfold least
  split <;> omega
private theorem least_left (a b : Int) : least a b ≤ a := by
  unfold least
  split <;> omega

/-- Clip inclusive width to the next change of cut index. -/
def clip (b : Nat) (y w : Int) : Int :=
  if b=1 then if y<M then least w (M-y-1) else w
  else if y<D3-M then least w (D3-M-y-1)
  else if y<D3+M then least w (D3+M-y-1) else w

theorem clip_le (b : Nat) (y w : Int) : clip b y w ≤ w := by
  unfold clip
  split <;> repeat' first | split | exact least_left _ _ | exact Int.le_refl _

theorem clip_cuts {b : Nat} (hb : b=1 ∨ b=2) {y w d : Int}
    (hd : 0 ≤ d) (hw : d ≤ clip b y w) : cuts b (y+d) = cuts b y := by
  rcases hb with rfl|rfl
  · change d ≤ (if y<M then least w (M-y-1) else w) at hw
    change (if y+d<M then 2 else 1) = (if y<M then 2 else 1)
    by_cases h : y<M
    · rw [if_pos h] at hw
      have a := (le_least.mp hw).2
      rw [if_pos h, if_pos (show y+d<M by omega)]
    · rw [if_neg h, if_neg (show ¬ y+d<M by omega)]
  · change d ≤ (if y<D3-M then least w (D3-M-y-1)
        else if y<D3+M then least w (D3+M-y-1) else w) at hw
    change (if y+d<D3-M then 3 else if y+d<D3+M then 2 else 1) =
      (if y<D3-M then 3 else if y<D3+M then 2 else 1)
    by_cases h : y<D3-M
    · rw [if_pos h] at hw
      have a := (le_least.mp hw).2
      rw [if_pos h, if_pos (show y+d<D3-M by omega)]
    rw [if_neg h] at hw
    rw [if_neg h, if_neg (show ¬ y+d<D3-M by omega)]
    by_cases h' : y<D3+M
    · rw [if_pos h'] at hw
      have a := (le_least.mp hw).2
      rw [if_pos h', if_pos (show y+d<D3+M by omega)]
    · rw [if_neg h', if_neg (show ¬ y+d<D3+M by omega)]

theorem tick_strip {b : Nat} (hb : b=1 ∨ b=2) {s : Cursor} {w d : Int}
    (hd : 0 ≤ d) (hw : d ≤ clip b s.y w) :
    tick b 0 (shift s d) = shift (tick b 0 s) d := by
  have hk := clip_cuts hb hd hw
  simp only [tick,shift,hk]
  congr 1
  omega

def coast : Nat → Cursor → Int → Cursor × Int
 | 0,s,w => (s,w)
 | k+1,s,w =>
    let s' := tick 2 0 s
    coast k (tick 1 0 s') (clip 1 s'.y (clip 2 s.y w))

theorem coast_ok (n : Nat) (s : Cursor) (w : Int) :
    (coast n s w).2 ≤ w ∧ ∀ d : Int, 0 ≤ d → d ≤ (coast n s w).2 →
    walk 0 n (shift s d) = shift (coast n s w).1 d := by
  induction n generalizing s w with
  | zero => exact ⟨Int.le_refl _,fun _ _ _ => rfl⟩
  | succ n ih =>
    let a := tick 2 0 s
    let w1 := clip 2 s.y w
    let w2 := clip 1 a.y w1
    have h := ih (tick 1 0 a) w2
    have h1 : w1 ≤ w := clip_le _ _ _
    have h2 : w2 ≤ w1 := clip_le _ _ _
    have h3 : (coast (n+1) s w).2 ≤ w2 := h.1
    refine ⟨Int.le_trans h3 (Int.le_trans h2 h1),?_⟩
    intro d hd hw
    have ha : d ≤ w2 := Int.le_trans hw h3
    have hb : d ≤ w1 := Int.le_trans ha h2
    rw [walk]
    unfold pair
    rw [tick_strip (Or.inr rfl) hd hb, tick_strip (Or.inl rfl) hd ha]
    exact h.2 d hd hw

def liftC (r i : Nat) (f : Int) (t : Nat) : Cursor :=
  ⟨(r+i)%6, f+(i:Int)*M, t⟩

def probe (r i : Nat) (z : Int) := coast 20 (liftC r i z 0) (M-z-1)

theorem probe_ok (r i t : Nat) (z f : Int)
    (lo : z ≤ f) (bound : f-z ≤ (probe r i z).2) :
    walk 0 20 (liftC r i f t) = shift (probe r i z).1 (f-z) := by
  unfold liftC
  rw [walk_extra 0 19 _ t 0]
  have e : (⟨(r+i)%6, f+(i:Int)*M, 0⟩ : Cursor) = shift (liftC r i z 0) (f-z) := by
    simp only [shift,liftC]
    congr 1
    omega
  rw [e]
  exact (coast_ok 20 (liftC r i z 0) (M-z-1)).2 _ (by omega) bound

def Low (s : Cursor) : Prop := 0 ≤ s.y ∧ s.y < 5*M

def Synced (r : Nat) (f : Int) : Prop :=
  ∃ x : Cursor, Low x ∧ ∀ i t : Nat, i < 5 → walk 0 20 (liftC r i f t) = x

def overlap (a b c d e : Cursor × Int) : Int × Bool :=
  let w := least a.2 (least b.2 (least c.2 (least d.2 e.2)))
  (w, decide (b.1=a.1 ∧ c.1=a.1 ∧ d.1=a.1 ∧ e.1=a.1 ∧
     0 ≤ a.1.y ∧ a.1.y+w < 5*M))

def band (r : Nat) (z : Int) : Int × Bool :=
  overlap (probe r 0 z) (probe r 1 z) (probe r 2 z) (probe r 3 z) (probe r 4 z)

theorem band_ok (r : Nat) (z f : Int)
    (ok : (band r z).2 = true) (lo : z ≤ f) (hi : f-z ≤ (band r z).1) :
    Synced r f := by
  unfold band overlap at ok hi
  simp only [decide_eq_true_eq] at ok
  simp only [le_least] at hi
  obtain ⟨eb,ec,ed,ee,bot,top⟩ := ok
  refine ⟨shift (probe r 0 z).1 (f-z), ?_, ?_⟩
  · unfold Low shift
    have e : f-z ≤ (band r z).1 := by
      simp only [band,overlap,le_least]
      exact hi
    change 0 ≤ (probe r 0 z).1.y+(f-z) ∧ (probe r 0 z).1.y+(f-z) < 5*M
    change (probe r 0 z).1.y+(band r z).1 < 5*M at top
    omega
  · intro i t h
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact probe_ok _ _ _ _ _ lo hi.1
    · rw [probe_ok _ _ _ _ _ lo hi.2.1,eb]
    · rw [probe_ok _ _ _ _ _ lo hi.2.2.1,ec]
    · rw [probe_ok _ _ _ _ _ lo hi.2.2.2.1,ed]
    · rw [probe_ok _ _ _ _ _ lo hi.2.2.2.2,ee]

def cover (r : Nat) : Nat → Int → Bool
  | 0,z => decide (M ≤ z)
  | k+1,z =>
      if M ≤ z then true
      else let b := band r z
           if b.2 then cover r k (z+b.1+1) else false

theorem cover_ok (r n : Nat) (z : Int) (ok : cover r n z = true) :
    ∀ f : Int, z ≤ f → f < M → Synced r f := by
  induction n generalizing z with
  | zero =>
    simp only [cover,decide_eq_true_eq] at ok
    intro f lo hi
    omega
  | succ n ih =>
    intro f lo hi
    rw [cover,if_neg (show ¬ M ≤ z by omega)] at ok
    dsimp only at ok
    split at ok
    · rename_i h
      by_cases hf : f-z ≤ (band r z).1
      · exact band_ok _ _ _ h lo hf
      · exact ih _ ok f (by omega) hi
    · contradiction

end Check295
