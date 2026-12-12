import Counter144

/-!
A continuation stack is written innermost frame first in Lean.
P discharges a preceding 11. Q prefixes X to an E answer or Z to
an A answer. Two natural numbers measure how far a computation can
penetrate such a stack before it needs an additional frame.
-/
namespace D144
open Out
inductive Frame | P | Q
abbrev Stack := List Frame

def Fold : Stack → Out → Out → Prop
  | [], p, r => p=r
  | .P::K, p, r => ∃ t, Apply p t ∧ Fold K t r
  | .Q::K, p, r => Fold K (wrap p) r
def Probe (K : Stack) (w : T) (r : Out) := ∃ p, Ret w p ∧ Fold K p r
def pushP : Nat → Stack → Stack
  | 0, K => K
  | n+1, K => .P :: pushP n K
theorem pushP_add (a b : Nat) (K : Stack) :
    pushP (a+b) K = pushP a (pushP b K) := by
  induction a with
  | zero => simp [pushP]
  | succ a ih => rw [Nat.succ_add,pushP,ih]; rfl

theorem pullP {K w r} (h : Probe (.P::K) w r) : Probe K (i (i w)) r := by
  obtain ⟨p,hp,t,ht,hr⟩ := h
  exact ⟨_,r11 hp ht,hr⟩
theorem pullQ {K w r} (h : Probe (.Q::K) (b w) r) : Probe K (b (y w)) r := by
  obtain ⟨p,hp,hr⟩ := h
  exact ⟨_,byRule hp,hr⟩
theorem pullMany {K w r} (n : Nat) (h : Probe (pushP n K) w r) :
    Probe K (ones (2*n) w) r := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,pad]
    exact ih (pullP h)

theorem foldClean (K : Stack) {p} (h : Clean p) : ∃ r, Fold K p r ∧ Clean r := by
  induction K generalizing p with
  | nil => exact ⟨p,rfl,h⟩
  | cons x K ih =>
    cases x with
    | Q => exact ih (cleanQ h)
    | P =>
      obtain ⟨t,ht,ht'⟩ := cleanP h
      obtain ⟨r,hr,hr'⟩ := ih (rowClean ht')
      exact ⟨_,⟨_,ht,hr⟩,hr'⟩

def EndsP (K : Stack) := ∃ L, K=L++[Frame.P]
theorem foldRow {K : Stack} (hk : EndsP K) {p} (h : Clean p) :
    ∃ r, Fold K p r ∧ RowExit r := by
  obtain ⟨L,rfl⟩ := hk
  induction L generalizing p with
  | nil =>
    obtain ⟨r,hr,hr'⟩ := cleanP h
    exact ⟨_,⟨_,hr,rfl⟩,hr'⟩
  | cons x K ih =>
    cases x with
    | Q => exact ih (cleanQ h)
    | P =>
      obtain ⟨t,ht,ht'⟩ := cleanP h
      obtain ⟨r,hr,hr'⟩ := ih (rowClean ht')
      exact ⟨_,⟨_,ht,hr⟩,hr'⟩

def mass : Stack → Nat
  | [] => 0
  | .P::K => mass K+1
  | .Q::K => mass K+2
def caps : Stack → Nat × Nat
  | [] => (0,0)
  | .P::K => (2*(caps K).2+1,(caps K).1)
  | .Q::K => ((caps K).1/2,2*(caps K).2)
def ca (K) := (caps K).1
def ce (K) := (caps K).2
def heights : Stack → Int × Int
  | [] => (0,0)
  | .P::K => ((heights K).2+1,(heights K).1)
  | .Q::K => ((heights K).1-1,(heights K).2+1)
def ha (K) := (heights K).1
def he (K) := (heights K).2

@[simp] theorem caP (K) : ca (.P::K) = 2*ce K+1 := rfl
@[simp] theorem caQ (K) : ca (.Q::K) = ca K/2 := rfl
@[simp] theorem ceP (K) : ce (.P::K) = ca K := rfl
@[simp] theorem ceQ (K) : ce (.Q::K) = 2*ce K := rfl
@[simp] theorem haP (K) : ha (.P::K) = he K+1 := rfl
@[simp] theorem haQ (K) : ha (.Q::K) = ha K-1 := rfl
@[simp] theorem heP (K) : he (.P::K) = ha K := rfl
@[simp] theorem heQ (K) : he (.Q::K) = he K+1 := rfl

/-- A decrement on the E side leaves room for a call on w.
The height estimate keeps a factor for every trailing zero. -/
structure DecE (K L : Stack) : Prop where
  size : mass L = mass K
  count : ce K = ce L + 1
  same : he L = he K
  gain : ∀ j : Nat, 2^j ∣ ce K → ha K + 2*j ≤ ha L + 2
  call : ∀ {w r}, Probe L w r → Fold K (e w) r

/-- A decrement on the carry side spends two units and exposes B(w).
Its height estimate uses the trailing zeros of floor(ca/2). -/
structure DecJ (K L : Stack) : Prop where
  size : mass L = mass K
  count : ca K = ca L + 2
  same : ha L = ha K
  gain : ∀ j : Nat, 2^j ∣ ca K/2 → he K + 2*j ≤ he L + 2
  call : ∀ {w r}, Probe L (b w) r → Fold K (a (o w)) r

private theorem divDouble {n j : Nat} (h : 2^(j+1) ∣ 2*n) : 2^j ∣ n := by
  obtain ⟨t,ht⟩ := h
  rw [Nat.pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc] at ht
  exact ⟨t,by omega⟩

theorem decEPP (K : Stack) : DecE (.P::.P::K) (.Q::K) := by
  refine ⟨rfl,by simp,by simp,?_,?_⟩
  · intro j h
    simp only [ceP,caP] at h
    cases j with
    | zero => simp; omega
    | succ j =>
      obtain ⟨t,ht⟩ := h
      rw [Nat.pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc] at ht
      omega
  · rintro w r ⟨p,hp,hf⟩
    exact ⟨_,.done _,_,.more hp,hf⟩

theorem decEQ {K L} (h : DecE K L) : DecE (.Q::K) (.P::.P::L) := by
  refine ⟨by simp [mass,h.size],by simp [h.count]; omega,
    by simp [h.same],?_,?_⟩
  · intro j hj
    simp only [ceQ] at hj
    simp only [haQ,haP,heP]
    cases j with
    | zero => have := h.gain 0 (by simp); omega
    | succ j => have := h.gain j (divDouble hj); omega
  · intro w r hp
    exact h.call (pullP (pullP hp))

theorem decEPQ {K L} (h : DecJ K L) : DecE (.P::.Q::K) (.P::.Q::L) := by
  refine ⟨by simp [mass,h.size],by simp [h.count],
    by simp [h.same],?_,?_⟩
  · intro j hj
    simp only [ceP,caQ] at hj
    simp only [haP,heQ]
    have := h.gain j hj
    omega
  · intro w r hp
    obtain ⟨p,hp',hf⟩ := pullP hp
    refine ⟨_,.done _,?_⟩
    exact h.call (w:=o (o (o w))) ⟨_,r11 (r100e (r0 w)) (.more hp'),hf⟩

theorem decJP {K L} (h : DecE K L) : DecJ (.P::K) (.P::L) := by
  refine ⟨by simp [mass,h.size],by simp [h.count]; omega,
    by simp [h.same],?_,?_⟩
  · intro j hj
    simp only [caP,show (2*ce K+1)/2=ce K by omega] at hj
    exact h.gain j hj
  · intro w r hp
    exact ⟨_,.more (r0 w),h.call (pullP hp)⟩

private theorem divEither {n j : Nat} (h : 2^j ∣ n/2) :
    2^(j+1) ∣ n ∨ 2^(j+1) ∣ n-1 := by
  obtain ⟨t,ht⟩ := h
  have a : n=2*(2^j*t) ∨ n-1=2*(2^j*t) := by omega
  rw [Nat.pow_succ,Nat.mul_comm (2^j)]
  rcases a with a | a
  · exact .inl ⟨t,by rw [Nat.mul_assoc]; exact a⟩
  · exact .inr ⟨t,by rw [Nat.mul_assoc]; exact a⟩

theorem decJQ {K L M} (h : DecJ K L) (g : DecJ L M) :
    DecJ (.Q::K) (.Q::M) := by
  refine ⟨by simp [mass,g.size,h.size],by simp [h.count,g.count],
    by simp [g.same,h.same],?_,?_⟩
  · intro j hj
    simp only [caQ] at hj
    simp only [heQ]
    have hc := h.count
    have hz := h.gain 0 (by simp)
    have gz := g.gain 0 (by simp)
    rcases divEither hj with h₁|h₂
    · have := h.gain (j+1) h₁
      omega
    · rw [show ca K/2-1=ca L/2 by omega] at h₂
      have := g.gain (j+1) h₂
      omega
  · intro w r hp
    have hl := g.call (pullQ hp)
    exact h.call ⟨_,bzRule _,hl⟩

theorem decAvailable (K : Stack) :
    (0 < ce K → ∃ L, DecE K L) ∧ (2 ≤ ca K → ∃ L, DecJ K L) := by
  have aux : ∀ n : Nat, ∀ K : Stack, mass K = n →
      (0 < ce K → ∃ L, DecE K L) ∧ (2 ≤ ca K → ∃ L, DecJ K L) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K hn
      subst n
      cases K with
      | nil => simp [ce,ca,caps]
      | cons x K =>
        cases x with
        | P =>
          constructor
          · intro h
            cases K with
            | nil => simp [ce,caps] at h
            | cons x K =>
              cases x with
              | P => exact ⟨_,decEPP K⟩
              | Q =>
                simp only [ceP,caQ] at h
                obtain ⟨L,hL⟩ := (ih (mass K) (by simp [mass]; omega) K rfl).2 (by omega)
                exact ⟨_,decEPQ hL⟩
          · intro h
            simp only [caP] at h
            obtain ⟨L,hL⟩ := (ih (mass K) (by simp [mass]) K rfl).1 (by omega)
            exact ⟨_,decJP hL⟩
        | Q =>
          have hk := ih (mass K) (by simp [mass]) K rfl
          constructor
          · intro h
            simp only [ceQ] at h
            obtain ⟨L,hL⟩ := hk.1 (by omega)
            exact ⟨_,decEQ hL⟩
          · intro h
            simp only [caQ] at h
            obtain ⟨L,hL⟩ := hk.2 (by omega)
            have hc := hL.count
            obtain ⟨M,hM⟩ := (ih (mass K) (by simp [mass]) L hL.size).2 (by omega)
            exact ⟨_,decJQ hL hM⟩
  exact aux (mass K) K rfl

theorem decE_iff (K : Stack) : (∃ L, DecE K L) ↔ 0 < ce K := by
  constructor
  · rintro ⟨L,h⟩
    have := h.count
    omega
  · exact (decAvailable K).1

theorem decJ_iff (K : Stack) : (∃ L, DecJ K L) ↔ 2 ≤ ca K := by
  constructor
  · rintro ⟨L,h⟩
    have := h.count
    omega
  · exact (decAvailable K).2
#print axioms decAvailable
end D144
