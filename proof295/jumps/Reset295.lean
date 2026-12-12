import jumps.Strip295

/-!
A whole even pair translates the residue class y − r M by −3 P modulo 6 M.
The last window of 20 pairs recovers the complete cursor in the low strip.
No real approximations or unbounded searches occur in this argument.
-/
namespace Check295
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def CompleteWindows : Prop :=
  ∀ r : Nat, r < 6 → ∀ f : Int, 0 ≤ f → f < M → Synced r f

def key (s : Cursor) : Int := (s.y-(s.r:Int)*M) % (6*M)
def center (z : Int) : Nat := (6-(z/M).toNat)%6
def rep (z : Int) := liftC (center z) 0 (z%M) 0

private theorem m_pos : (0:Int) < M := by decide

private theorem key_step (r k d b : Nat) (y : Int) :
    key ⟨(r+k+3*0+d)%6, y+(↑(k+d):Int)*M-(b:Int)*P,d⟩ =
    ((y-(r:Int)*M)%(6*M)-(b:Int)*P)%(6*M) := by
  simp only [key, M, P, Nat.mul_zero, Nat.add_zero, Int.natCast_add]
  omega

theorem key_tick (s : Cursor) (b : Nat) :
    key (tick b 0 s) = (key s-(b:Int)*P) % (6*M) := by
  unfold tick
  exact key_step _ _ _ _ _

theorem key_pair (s : Cursor) : key (pair 0 s) = (key s-3*P) % (6*M) := by
  rw [pair,key_tick,key_tick]
  unfold M P
  omega

theorem key_walk (n : Nat) (s : Cursor) :
    key (walk 0 n s) = (key s-3*(n:Int)*P) % (6*M) := by
  induction n generalizing s with
  | zero =>
    simp [walk,key,Int.emod_emod]
  | succ n ih =>
    rw [walk,ih,key_pair]
    simp only [M,P,Int.natCast_succ]
    omega

theorem walk_r (n : Nat) (s : Cursor) : (walk 0 (n+1) s).r < 6 := by
  rw [show n+1= n+1 by rfl,walk_add]
  change (_ : Nat) % 6 < 6
  exact Nat.mod_lt _ (by decide)

theorem rep_exists (s : Cursor) (hr : s.r < 6) (hs : Low s) :
    ∃ i : Nat, i < 5 ∧ s = liftC (center (key s)) i ((key s)%M) s.t := by
  rcases s with ⟨r,y,t⟩
  change r<6 at hr
  change 0 ≤ y ∧ y < 5*M at hs
  refine ⟨(y/M).toNat, ?_, ?_⟩
  · unfold M at *
    omega
  · simp only [liftC,center,key,M]
    unfold M at hs
    congr 1 <;> omega

theorem reset_window (good : CompleteWindows) (s : Cursor) (hr : s.r < 6) (hs : Low s) :
    Low (walk 0 20 s) ∧ walk 0 20 s = walk 0 20 (rep (key s)) := by
  have hc : center (key s)<6 := Nat.mod_lt _ (by decide)
  have hm := Int.emod_nonneg (key s) (Int.ne_of_gt m_pos)
  have hu := Int.emod_lt_of_pos (key s) m_pos
  obtain ⟨x,l,h⟩ := good _ hc _ hm hu
  obtain ⟨i,lt,eq⟩ := rep_exists s hr hs
  have eq1 := (congrArg (walk 0 20) eq).trans (h i s.t lt)
  exact ⟨eq1.symm ▸ l,eq1.trans (h 0 0 (by decide)).symm⟩

theorem reset_iter (good : CompleteWindows) (s : Cursor) (hr : s.r < 6) (hs : Low s)
    (n : Nat) : Low (walk 0 (20*n) s) ∧ (walk 0 (20*n) s).r < 6 := by
  induction n with
  | zero => simpa only [Nat.mul_zero,walk] using And.intro hs hr
  | succ n ih =>
    rw [Nat.mul_succ,walk_add]
    exact ⟨(reset_window good _ ih.2 ih.1).1,walk_r 19 _⟩

def reset (s : Cursor) (n : Nat) : Cursor :=
  walk 0 20 (rep ((key s - 3*((20*n:Nat):Int)*P) % (6*M)))

theorem reset_exact (good : CompleteWindows) {s : Cursor} (hr : s.r < 6) (hs : Low s)
    (n : Nat) : reset s n = walk 0 (20*n+20) s := by
  have ⟨h,k⟩ := reset_iter good s hr hs n
  unfold reset
  rw [← key_walk,walk_add]
  exact (reset_window good _ k h).2.symm

def lowJump (u : Nat) (s : Cursor) (cnt : Nat) : Nat × Cursor :=
  if u=0 ∧ s.r < 6 ∧ 0 ≤ s.y ∧ s.y < 5*M ∧ 40 ≤ cnt then
    let n := cnt/20-1
    (20*n+20,reset s n)
  else (0,s)

theorem low_spec (good : CompleteWindows) (u : Nat) (s : Cursor) (cnt : Nat) :
    (lowJump u s cnt).1 ≤ cnt ∧ (lowJump u s cnt).2 = walk u (lowJump u s cnt).1 s := by
  unfold lowJump
  split
  next h =>
    obtain ⟨rfl,hr,l,k,hh⟩ := h
    exact ⟨show 20*(cnt/20-1)+20 ≤ cnt by omega,reset_exact good hr ⟨l,k⟩ _⟩
  exact ⟨Nat.zero_le _,rfl⟩

#print axioms low_spec
end Check295
