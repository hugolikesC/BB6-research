import reader.Read295

/-!
Small exact reader for the initial queue. Instead of evaluating the
recursive functions fibB and height at every stage, keep two consecutive
values. The recurrence and both height formulas are proved below.
-/
namespace Bell295.WarmReader
set_option autoImplicit false

structure Cursor where
  i : Nat
  a : Nat
  b : Nat
  deriving Repr

namespace Cursor

def level (s : Cursor) := s.i+1
def Good (s : Cursor) := s.a = fibB s.i ∧ s.b = fibB s.level
def next (s : Cursor) : Cursor := ⟨s.i+1,s.b,s.b+s.a+2⟩
def high (s : Cursor) := (2*s.b+s.a+6) - s.level
def low (s : Cursor) := (s.b+s.a+4) - s.i

theorem Good.next {s : Cursor} (g : s.Good) : s.next.Good := by
  obtain ⟨ha,hb⟩ := g
  exact ⟨hb, by change s.b+s.a+2=fibB (s.i+2); rw [fibB,ha,hb]; rfl⟩

theorem Good.high {s : Cursor} (g : s.Good) : s.high = height s.level := by
  have h := height_B s.level
  have h1 : fibB (s.level+1) = s.b+s.a+2 := by
    rw [g.1,g.2]; rfl
  have h2 : fibB (s.level+2) = s.b+s.a+2+s.b+2 := by
    rw [fibB,h1,g.2]
  rw [h2] at h
  unfold Cursor.high
  omega

theorem Good.low {s : Cursor} (g : s.Good) : s.low = height (s.level-1) := by
  have h := height_B s.i
  have h1 : fibB (s.i+2) = s.b+s.a+2 := by rw [g.1,g.2]; rfl
  rw [h1] at h
  unfold Cursor.low level
  rw [Nat.add_sub_cancel]
  omega

def advance (s : Cursor) : Nat → Cursor
  | 0 => s
  | k+1 => (s.advance k).next

theorem Good.advance {s : Cursor} (g : s.Good) (k : Nat) : (s.advance k).Good := by
  induction k with
  | zero => exact g
  | succ k ih => exact ih.next

theorem advance_level (s : Cursor) (k : Nat) : (s.advance k).level = s.level + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (s.advance k).level + 1 = s.level + k + 1
    rw [ih]

def legal (b z w : Nat) : Bool :=
  decide (w < b ∨ (b+2 ≤ w ∧ w+2 ≤ z) ∨ (z+1 ≤ w ∧ w+2 ≤ 2*z))

theorem legal_ok {i b z w : Nat} (be : b = fibB i) (ze : z = fibB (i+2))
    (h : legal b z w = true) : Clear i w := by
  rw [be,ze] at h
  unfold Clear
  exact of_decide_eq_true h

/-- At delay two, the first check is one level earlier and the second
uses the incremented value. No entry with a larger delay is accepted. -/
def safe (s : Cursor) (t v : Nat) : Bool :=
  match t with
  | 0 => true
  | 1 => legal s.b (2*s.b+s.a+4) v
  | 2 => legal s.a (s.b+s.a+2) v && legal s.b (2*s.b+s.a+4) (v+1)
  | _ => false

theorem Good.safe {s : Cursor} (g : s.Good) {t v : Nat} (h : s.safe t v = true) :
    AllClear s.level t v := by
  have ha : fibB (s.i+2) = s.b+s.a+2 := by rw [g.1,g.2]; rfl
  have hb : fibB (s.level+2) = 2*s.b+s.a+4 := by
    have eq : fibB (s.level+2) = fibB (s.i+2)+s.b+2 := by rw [g.2]; rfl
    rw [eq,ha]
    omega
  intro j hj
  rcases t with _|_|_|t
  · omega
  · obtain rfl : j = 0 := by omega
    simp only [level,Nat.add_sub_cancel,Nat.add_zero]
    exact legal_ok g.2 hb.symm h
  · simp only [Cursor.safe,Bool.and_eq_true] at h
    by_cases e : s.i = 0
    · have hs : s.a=0 ∧ s.b=1 := by rw [g.1,g.2]; simp [level,e,fibB]
      simp only [legal,decide_eq_true_eq,hs.1,hs.2] at h
      omega
    have hlev : s.level-2+1=s.i := by unfold level; omega
    rw [hlev]
    have two : j = 0 ∨ j = 1 := by omega
    rcases two with rfl|rfl
    · exact legal_ok g.1 ha.symm h.1
    · exact legal_ok g.2 hb.symm h.2
  · contradiction

/-- Try the first three levels. A separate endpoint test checks the
actual bracket, so exhaustion can only give rejection. -/
def probe (s : Cursor) (target : Nat) : Cursor :=
  if target < s.next.high then s.next
  else if target < s.next.next.high then s.next.next
  else s.next.next.next

theorem Good.probe {s : Cursor} (g : s.Good) (target : Nat) : (s.probe target).Good := by
  unfold Cursor.probe
  split
  · exact g.next
  split
  · exact g.next.next
  · exact g.next.next.next

def tick (s : Cursor) (t v : Nat) : Option (Cursor × Nat) :=
  let target := s.high + v + t
  let q := s.probe target
  if s.safe t v && decide (s.level < q.level ∧ q.low ≤ target ∧ target < q.high) then
    let d := delay q.level (((s.high - t)%2 + v)%2)
    some (q.advance d,d)
  else none

theorem tick_ok {s u : Cursor} {t v w : Nat} (g : s.Good)
    (check : s.tick t v = some (u,w)) :
    u.Good ∧ ∀ Q, ReadCert u.level w Q → ReadCert s.level t (v::Q) := by
  simp only [tick] at check
  split at check
  next ok =>
    obtain ⟨safe, bracket⟩ := Bool.and_eq_true _ _ |>.mp ok
    cases check
    let q := s.probe (s.high + v + t)
    have hq : q.Good := g.probe _
    have cross : Cross s.level t v q.level := by
      have h := of_decide_eq_true bracket
      change s.level < q.level ∧ q.low ≤ s.high + v + t ∧ s.high + v + t < q.high at h
      rw [hq.low,hq.high,g.high] at h
      exact h
    refine ⟨hq.advance _,fun Q hr => .read (g.safe safe) cross ?_⟩
    rw [advance_level] at hr
    have hw : delay q.level (((s.high - t)%2 + v)%2) = waitFor s.level t v q.level := by
      rw [g.high]; rfl
    change ReadCert (q.level + delay q.level (((s.high-t)%2 + v)%2))
      (delay q.level (((s.high-t)%2 + v)%2)) Q at hr
    rw [hw] at hr
    exact hr
  · contradiction

end Cursor

def scan : List Nat → Cursor → Nat → Option (Nat × Nat)
  | [],s,t => some (s.level,t)
  | v::vs,s,t =>
    match s.tick t v with
    | none => none
    | some (u,w) => scan vs u w

theorem scan_ok {L : List Nat} {s : Cursor} {t n d : Nat} (g : s.Good)
    (h : scan L s t = some (n,d)) (tail : List Nat) (r : ReadCert n d tail) :
    ReadCert s.level t (L ++ tail) := by
  induction L generalizing s t with
  | nil => cases h; exact r
  | cons v vs ih =>
    rw [scan] at h
    cases step : s.tick t v with
    | none => rw [step] at h; contradiction
    | some z =>
      rcases z with ⟨u,w⟩
      rw [step] at h
      obtain ⟨gu,f⟩ := Cursor.tick_ok g step
      exact f _ (ih gu h)

def start : Cursor := ⟨3,6,11⟩
theorem start_ok : start.Good := by exact ⟨rfl,rfl⟩

end Bell295.WarmReader
