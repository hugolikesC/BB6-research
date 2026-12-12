import Witness

/- Exact endpoints, ruling out unseen blank excursions. -/
namespace Audit.Window
set_option autoImplicit false
set_option maxRecDepth 4096
open Q Move

def width (s : Frame) := s.l.length + s.r.length

theorem increase {s u : Frame} (step : stepF s = some u) :
    width s ≤ width u ∧ s.l.length < width u := by
  rcases s with ⟨q,l,r⟩
  by_cases hz : q = Z
  · simp [stepF,hz] at step
  simp only [stepF, if_neg hz] at step
  obtain ⟨w,d,z,eq⟩ : ∃ w d z, champ q (r.headD false) = (w,d,z) := ⟨_,_,_,rfl⟩
  rw [eq] at step
  cases d with
  | R =>
    change some (Frame.mk z (w::l) r.tail) = some u at step
    cases Option.some.inj step
    simp [width]
    omega
  | L =>
    cases l with
    | nil => contradiction
    | cons b l =>
      change some (Frame.mk z l (b::w::r.tail)) = some u at step
      cases Option.some.inj step
      simp [width]
      omega

theorem reads {s e : Frame} {c : Raw} {n : Nat} (p : Path s n e) (m : Match c s) :
    width s ≤ width e ∧
    ∀ j, j < n → -16 ≤ (run champ j c).p ∧ (run champ j c).p ≤ (width e:Int)-17 := by
  unfold Path at p
  induction n generalizing c s with
  | zero => rw [sim, Option.some.injEq] at p; subst e; exact ⟨Nat.le_refl _,by omega⟩
  | succ n ih =>
    rw [sim] at p
    cases st : stepF s with
    | none => simp [st] at p
    | some u =>
      rw [st] at p
      have h : Path s 1 u := by rw [Path,sim,st]; rfl
      have live : Match (step champ c) u := (physical m h).1
      obtain ⟨wu,safe⟩ := ih p live
      obtain ⟨lw,rw⟩ := increase st
      refine ⟨Nat.le_trans lw wu,?_⟩
      intro j hj
      cases j with
      | zero =>
        have v := m.2
        rw [run,v]; omega
      | succ j => exact safe _ (by omega)

theorem pad_last (l : Bits) : pad (l++[true]) l.length = true := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih

theorem encoded_end (w l : Bits) : ∃ x, encode w (l++[true]) = x++[true] := by
  induction w with
  | nil => exact ⟨l,rfl⟩
  | cons b w ih =>
    obtain ⟨x,h⟩ := ih
    exact ⟨bit b ++ x,by rw [encode,h,List.append_assoc]⟩

theorem endpoints (c : Raw) (s : Frame) (h : Match c s)
    (hl : ∃ x, s.l = x++[true]) (hr : ∃ x, s.r = x++[true]) :
    c.cells (-16) = true ∧ c.cells ((width s:Int)-17) = true := by
  obtain ⟨l,x⟩ := hl
  obtain ⟨r,y⟩ := hr
  obtain ⟨v,p⟩ := h
  have a := congrArg (fun z => z.l l.length) v
  have b : ∀ i : Nat, c.cells (c.p + (i:Int)) = pad s.r i := by
    intro i
    cases i with
    | zero =>
      have h0 := congrArg View.bit v
      simpa [view,decode,right] using h0
    | succ i =>
      have h0 := congrArg (fun z => z.r i) v
      change c.cells (c.p+1+(i:Int)) = pad s.r (i+1) at h0
      rw [show c.p+↑(i+1) = c.p+1+(i:Int) by omega]
      exact h0
  change c.cells (c.p-1-(l.length:Int)) = pad s.l l.length at a
  rw [x,List.length_append] at p
  have d : ([true] : Bits).length = 1 := rfl
  rw [x,pad_last,show c.p-1-(l.length:Int) = -16 by omega] at a
  have k := b r.length
  rw [y,pad_last] at k
  have e : (width s:Int)-17=c.p+(r.length:Int) := by
    unfold width
    rw [x,y,List.length_append,List.length_append]
    omega
  rw [e]
  exact ⟨a,k⟩

def Read (n : Nat) (i : Int) := ∃ j, j < n ∧ (run champ j blank).p = i

theorem written (n : Nat) (i : Int) (h : (run champ n blank).cells i = true) : Read n i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hit : (run champ n blank).p = i
    · exact ⟨n,by omega,hit⟩
    have keep (s : Raw) (a : s.p ≠ i) : (step champ s).cells i = s.cells i := by
      by_cases hz : s.q = Z
      · simp [step,hz]
      · obtain ⟨b,d,z,e⟩ : ∃ b d z, champ s.q (s.cells s.p) = (b,d,z) := ⟨_,_,_,rfl⟩
        simp [step,hz,e,Ne.symm a]
    rw [run_add] at h
    change (step champ (run champ n blank)).cells i = true at h
    obtain ⟨j,hj,e⟩ := ih ((keep _ hit).symm.trans h)
    exact ⟨j,by omega,e⟩

theorem between (n : Nat) (i : Int)
    (h : min 0 (run champ n blank).p ≤ i ∧ i ≤ max 0 (run champ n blank).p) :
    Read (n+1) i := by
  induction n with
  | zero =>
    change min 0 (0:Int) ≤ i ∧ i ≤ max 0 (0:Int) at h
    exact ⟨0,by omega,show (0:Int) = i by omega⟩
  | succ n ih =>
    by_cases h1 : (run champ (n+1) blank).p = i
    · exact ⟨n+1,by omega,h1⟩
    have small (s : Raw) : -1 ≤ (step champ s).p-s.p ∧ (step champ s).p-s.p ≤ 1 := by
      rw [motion]
      unfold shift delta
      split <;> first | omega | (split <;> omega)
    have e : run champ (n+1) blank = step champ (run champ n blank) := by rw [run_add]; rfl
    have d := small (run champ n blank)
    rw [←e] at d
    obtain ⟨j,hj,p⟩ := ih (by omega)
    exact ⟨j,by omega,p⟩

def Seed.high (a : Seed) : Int := a.pos + 3*(a.s.b:Int)+1

theorem region_read (a : Seed) (n : Nat) (path : Path blankF n a.endF) :
    (run champ n blank).cells (-16) = true ∧
    (run champ n blank).cells a.high = true ∧
    ∀ i, Read n i ↔ -16 ≤ i ∧ i ≤ a.high := by
  have eq : (width a.endF:Int)-17 = a.high := by
    unfold width Seed.endF
    rw [(result a.w.length a.q a.s.b).1]
    have r : (terminal a.w.length a.q a.s.b).r.length=3*a.s.b+2 := List.length_replicate ..
    rw [r]
    unfold Seed.high Seed.pos
    omega
  have l : ∃ x, a.endF.l = x++[true] := by
    obtain ⟨u,v⟩ := encoded_end (fresh a.w.length a.q) [true,true,false,true,true]
    change region 0 a.w.length a.q = _ at v
    unfold Seed.endF terminal
    dsimp only
    rw [v,← List.append_assoc]
    exact ⟨_,rfl⟩
  have r : ∃ x, a.endF.r = x++[true] :=
    ⟨fill (3*a.s.b+1),fill_add (3*a.s.b+1) 1⟩
  have e := endpoints _ _ (physical init path).1 l r
  rw [eq] at e
  refine ⟨e.1,e.2,?_⟩
  intro i
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [←eq]
    exact (reads path init).2 j hj
  · intro h
    obtain ⟨j,hj,q⟩ := written _ _ e.1
    obtain ⟨k,hk,z⟩ := written _ _ e.2
    by_cases left : i ≤ 0
    · obtain ⟨u,hu,p⟩ := between j i (by omega)
      exact ⟨u,by omega,p⟩
    · obtain ⟨u,hu,p⟩ := between k i (by omega)
      exact ⟨u,by omega,p⟩

theorem footprint :
    (run champ Tally blank).cells (-16) = true ∧
    (run champ Tally blank).cells (third).high = true ∧
    ∀ i, Read Tally i ↔ -16 ≤ i ∧ i ≤ (third).high :=
  region_read third Tally witness

#print axioms footprint
end Audit.Window
