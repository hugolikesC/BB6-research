import Std
/- Supporting lemmas for the two obstruction arguments.
   The finite arrays and the reduction to these hypotheses are separate. -/
namespace Late.Packing

variable {α β : Type}

def total (f : α → Int) : List α → Int
  | [] => 0
  | a::l => f a + total f l

private theorem additive (f : α → Int) (a b : List α) :
    total f (a++b)=total f a+total f b := by
  induction a with
  | nil => simp [total]
  | cons x l ih => simp only [List.cons_append,total,ih]; omega

private theorem nonnegative (f : α → Int) (hf : ∀ x, 0 ≤ f x) (l : List α) :
    0 ≤ total f l := by
  induction l with
  | nil => simp [total]
  | cons x l ih => have := hf x; rw [total]; omega

private theorem subsetBound (f : α → Int) (hf : ∀ x, 0 ≤ f x) {a b : List α}
    (nd : a.Nodup) (sub : a ⊆ b) : total f a ≤ total f b := by
  induction a generalizing b with
  | nil => exact nonnegative f hf b
  | cons x l ih =>
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨u,v,e⟩ := List.append_of_mem (sub (by simp : x ∈ x::l))
    subst b
    have sub' : l ⊆ u ++ v := by
      intro y hy
      have h := sub (List.mem_cons.mpr (.inr hy))
      rw [List.mem_append,List.mem_cons] at h
      rw [List.mem_append]
      rcases h with h|h|h
      · exact .inl h
      · subst y; contradiction
      · exact .inr h
    have h := ih nd' sub'
    rw [additive] at h
    rw [total,additive,total]
    omega

private theorem permTotal (f : α → Int) {a b : List α} (h : a.Perm b) :
    total f a=total f b := by
  induction h with
  | nil => rfl
  | cons x p ih => simp only [total,ih]
  | swap x y l => simp only [total]; omega
  | trans _ _ ih jh => exact ih.trans jh

def upper (f : β → Int) : List β → Int
  | [] => 0
  | a::l => max (f a) (upper f l)

private theorem upperNonneg (f : β → Int) (l : List β) : 0 ≤ upper f l := by
  induction l with
  | nil => simp [upper]
  | cons a l ih => rw [upper]; omega

private theorem below (f : β → Int) {d : β} {l : List β} (h : d ∈ l) :
    f d ≤ upper f l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [upper]
    rcases List.mem_cons.mp h with h|h
    · subst d; omega
    · have := ih h; omega

def charge (F : α → β → Int) (d : α → β) (P : β → Int)
    (options : α → List β) (w : α) : Int :=
  upper (fun t => F w t + P (d w) - P t) (options w)

/-- An integer potential bounds the total score of any feasible permutation
of any distinct subcollection. No optimality or transitivity is required. -/
theorem packing (F : α → β → Int) (d : α → β) (P : β → Int)
    (options : α → List β) (σ : α → α) (T words : List α)
    (nd : T.Nodup) (sub : T ⊆ words) (perm : (T.map σ).Perm T)
    (ok : ∀ w ∈ T, d (σ w) ∈ options w) :
    total (fun w => F w (d (σ w))) T ≤ total (charge F d P options) words := by
  let f := fun w => F w (d (σ w))
  let g := fun w => P (d w)
  let B := charge F d P options
  have eq := permTotal g perm
  have calcBound : ∀ l : List α, (∀ w ∈ l, d (σ w) ∈ options w) →
      total f l + total g l - total g (l.map σ) ≤ total B l := by
    intro l
    induction l with
    | nil => simp [total]
    | cons w l ih =>
      intro adm
      have u := ih (by intro v hv; exact adm v (List.mem_cons.mpr (.inr hv)))
      have v : f w+g w-g (σ w) ≤ B w :=
        below (fun t => F w t+P (d w)-P t) (adm w (by simp))
      simp only [List.map_cons,total]
      omega
  have ht := calcBound T ok
  have hab : total B T ≤ total B words :=
    subsetBound B (fun _ => upperNonneg _ _) nd sub
  change total f T ≤ total B words
  omega

private theorem count (l : List α) : total (fun _ => 1) l = l.length := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total,List.length_cons,ih]; omega

/-- The numerator-count contradiction on 447. -/
theorem no447 (p : List Nat) (q G : Nat) (odd : q%2=1) (nd : p.Nodup)
    (range : ∀ v ∈ p, 0<v ∧ v<q ∧ v%2=0)
    (pos : 0<G) (even : G%2=0) (div : q ∣ G) (lim : G≤4*p.length) : False := by
  let evens := (List.range ((q-1)/2)).map (fun i => 2*(i+1))
  have sub : p ⊆ evens := by
    intro v hv
    obtain ⟨h1,h2,h3⟩ := range v hv
    apply List.mem_map.mpr
    exact ⟨v/2-1, List.mem_range.mpr (by omega), by omega⟩
  have card := subsetBound (fun _ : Nat => 1) (by simp) nd sub
  rw [count,count] at card
  simp only [evens,List.length_map,List.length_range] at card
  obtain ⟨k,hk⟩ := div
  rw [hk,Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod] at even
  have nk : k ≠ 0 := by intro z; rw [z,Nat.mul_zero] at hk; omega
  have h := Nat.mul_le_mul_left q (show 2≤k by omega)
  omega

/-- The two additive differences in 3E' for one L letter. -/
theorem remainders (q p t : Int) (h : 3*t=4*p-q) :
    (-9*q-12*t)-(-5*q) = -16*p ∧ (-7*q-18*t)-(-5*q) = 4*q-24*p := by
  omega

/-- After factoring out 4^t for the intervening R letters, one
of two additional pairs agrees modulo 64. -/
theorem secondCollision (q p : Int) (odd : q%2=1) :
    (p%2=0 ∧ 64 ∣ 4*(4*q-24*p)+16*(4*p-q)) ∨
    (p%2=1 ∧ 64 ∣ 4*(4*q-24*p)-16*(4*p-q)) := by omega

#print axioms packing
#print axioms no447
#print axioms remainders
#print axioms secondCollision

/-- The three possible L turns in offset coordinates, with t the
numerator after the step and e and u the two offsets. -/
def L (q t e u : Int) : Prop :=
    4*e-3*u=9*q+12*t ∨ 4*e-3*u=7*q+18*t ∨ 4*e-3*u=5*q

theorem residueL {q t p e u : Int} (hp : 3*t=4*p-q) (a : L q t e u) :
    t%4 = q%4 ∧ u%4 = q%4 := by
  unfold L at a
  omega

theorem spreadL {q t e f u v W : Int} (hq : 0≤q) (ht : 0≤t) (a : L q t e u)
    (b : L q t f v) (w : u-v≤W) :
    4*(e-f) ≤ 3*W+max (4*q+12*t) (2*q+18*t) := by
  unfold L at a b
  omega

private theorem fourmod (n : Nat) : 4^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem cancel3 {n x y : Nat} (he : (3*x)%(4^n)=(3*y)%(4^n)) :
    x%(4^n)=y%(4^n) := by
  let v := (2*4^n+1)/3
  have h : 3*v=1+2*4^n := by
    have := fourmod n
    unfold v
    omega
  have hx : (3*x*v)%4^n=(3*y*v)%4^n := by rw [Nat.mul_mod,he,←Nat.mul_mod]
  rw [show 3*x*v = 3*v*x by ac_rfl, show 3*y*v=3*v*y by ac_rfl,h] at hx
  simp only [Nat.add_mul,Nat.one_mul,show ∀ a : Nat, 2*4^n*a=4^n*(2*a) from
    fun a => by ac_rfl, Nat.add_mul_mod_self_left] at hx
  exact hx

private theorem cancelCommon {r x y : Nat} (hx : x<3) (hy : y<3)
    (h : (r+x)%3=(r+y)%3) : x=y := by
  have e : (r+x+2*r)%3=(r+y+2*r)%3 := by rw [Nat.add_mod,h,←Nat.add_mod]
  rw [show r+x+2*r=x+3*r by omega,show r+y+2*r=y+3*r by omega,
    Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at e
  exact e

/-- A common n-letter direction word fixes the ending numerator.
The congruence on the power-of-three multiple is the one obtained from
the homogeneous affine equation for that word. -/
theorem uniqueNumerator (n l x y q : Nat) (hq : q≤3*4^n) (hx : x<q) (hy : y<q)
    (h3 : x%3=y%3) (hw : (3^l*x)%4^n=(3^l*y)%4^n) : x=y := by
  have h4 : x%4^n=y%4^n := by
    induction l with
    | zero => simpa using hw
    | succ l ih =>
      apply ih
      rw [Nat.pow_succ,Nat.mul_comm (3^l),Nat.mul_assoc,Nat.mul_assoc] at hw
      exact cancel3 hw
  have ax := Nat.mod_add_div x (4^n)
  have ay := Nat.mod_add_div y (4^n)
  have tx : x/4^n < 3 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)
  have ty : y/4^n < 3 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (by omega)
  have h : (x%4^n+4^n*(x/4^n))%3=(y%4^n+4^n*(y/4^n))%3 := by rw [ax,ay,h3]
  rw [Nat.add_mod,Nat.mul_mod,fourmod,Nat.one_mul,
      Nat.add_mod (y%4^n),Nat.mul_mod,fourmod,Nat.one_mul,h4] at h
  simp only [Nat.mod_mod,Nat.mod_eq_of_lt tx,Nat.mod_eq_of_lt ty] at h
  have eq := cancelCommon tx ty h
  rw [eq,h4] at ax
  omega

#print axioms residueL
#print axioms spreadL
#print axioms uniqueNumerator

end Late.Packing
