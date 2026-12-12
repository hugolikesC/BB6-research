import jumps.High295
import jumps.Reset295

/-!
The search for a long displacement is allowed to fail. A successful result
records exactly the state after every requested pair, or a hit on a singleton.
The recursion bound applies to compressed operations only.
-/
namespace Check295
open Bell295 Bell295.Writer
set_option autoImplicit false
set_option maxRecDepth 4096

def leapPair (u : Nat) (s : Cursor) (cnt : Nat) : Nat × Cursor :=
  let h := if 5*M ≤ s.y then high u s cnt else lowJump u s cnt
  if h.1 = 0 then (1,pair u s) else h

theorem leap_specification (g : CompleteWindows) (u : Nat) (s : Cursor) (cnt : Nat)
    (h : 0 < cnt) :
    (leapPair u s cnt).1 ≤ cnt ∧
    (leapPair u s cnt).2 = walk u (leapPair u s cnt).1 s := by
  let a := if 5*M ≤ s.y then high u s cnt else lowJump u s cnt
  have good : a.1 ≤ cnt ∧ a.2 = walk u a.1 s := by
    unfold a
    split
    · exact ⟨high_le u s cnt,high_correct u s cnt⟩
    · exact low_spec g u s cnt
  change (if a.1=0 then (1,pair u s) else a).1 ≤ cnt ∧
    (if a.1=0 then (1,pair u s) else a).2 = walk u (if a.1=0 then (1,pair u s) else a).1 s
  split
  · exact ⟨h,rfl⟩
  · exact good

def fast (u : Nat) : Nat → Cursor → Nat → Option Cursor
| 0,s,n => if n=0 then some s else none
| k+1,s,n => if n=0 then some s else
    let a := leapPair u s n
    fast u k a.2 (n-a.1)

theorem fast_correct (g : CompleteWindows) (u fuel : Nat) (s : Cursor) (n : Nat)
    (t : Cursor) (ok : fast u fuel s n = some t) : t = walk u n s := by
  induction fuel generalizing s n with
  | zero =>
    by_cases e : n=0
    · subst n
      simpa [fast,walk] using ok.symm
    · simp [fast,e] at ok
  | succ j ih =>
    by_cases e : n=0
    · subst n
      simpa [fast,walk] using ok.symm
    rw [fast,if_neg e] at ok
    have ⟨lt,eq⟩ := leap_specification g u s n (by omega)
    have a := ih _ _ ok
    rw [eq, ← walk_add, Nat.add_sub_of_le lt] at a
    exact a

theorem prependPairs (u n : Nat) (s : Cursor) {rest : List Mark}
    (h : Pass (walk u n s) rest) : Pass s (pairMarks u n ++ rest) := by
  induction n generalizing s with
  | zero => exact h
  | succ k ih =>
    rw [walk] at h
    have a := ih _ h
    simp only [pairMarks,List.cons_append]
    exact .read (by change 1 ≤ 2 ∧ 2 ≤ 3; decide) (fun q => (by decide : ¬ 2=3) q.1)
      (.read (by change 1 ≤ 1 ∧ 1 ≤ 3; decide) (fun q => (by decide : ¬ 1=3) q.1) a)

inductive Result where
| error
| reached
| more (s : Cursor)
deriving DecidableEq, Repr

def Sufficient : Result → List Mark → Prop
| .error,_ => False
| .reached,_ => True
| .more c,m => Pass c m

def consume : Batch → Cursor → Result
| .one b u,c =>
    if 1 ≤ b ∧ b ≤ 3 then
        if hit b c.t c.y then .reached else .more (tick b u c)
    else .error
| .pairs n u,c =>
    match fast u 80 c n with
    | none => .error
    | some d => .more d

def nextResult (b : Batch) : Result → Result
| .more s => consume b s
| .reached => .reached
| .error => .error

def replay : List Batch → Result → Result
| [],r => r
| b::bs,r => replay bs (nextResult b r)

theorem step_sound (g : CompleteWindows) (b : Batch) (r : Result) (rest : List Mark)
    (h : Sufficient (nextResult b r) rest) : Sufficient r (b.marks ++ rest) := by
  cases r with
  | reached => trivial
  | error => exact h
  | more s =>
    cases b with
    | one k u =>
      simp only [nextResult,consume] at h
      split at h
      next valid =>
        split at h
        next stop => exact Pass.stop (s:=s) (m:=⟨k,u⟩) (ms:=rest) valid stop
        next safe => exact Pass.read (s:=s) (m:=⟨k,u⟩) (ms:=rest) valid safe h
      · exact False.elim h
    | pairs n u =>
      simp only [nextResult,consume] at h
      split at h
      · exact False.elim h
      next t ok =>
        change Pass t rest at h
        rw [fast_correct g _ _ _ _ _ ok] at h
        exact prependPairs u n s h

/-- Composition of segment certificates only exposes their endpoints. -/
def Link (b : List Batch) (s t : Result) : Prop :=
  ∀ rest : List Mark, Sufficient t rest → Sufficient s (expand b ++ rest)

theorem replay_sound (g : CompleteWindows) (b : List Batch) (s : Result) :
    Link b s (replay b s) := by
  induction b generalizing s with
  | nil => exact fun _ a => a
  | cons b bs ih =>
    intro rest h
    rw [expand,List.append_assoc]
    exact step_sound g b s _ (ih _ rest h)

theorem segment (g : CompleteWindows) {b : List Batch} {s t : Result}
    (h : replay b s = t) : Link b s t := h ▸ replay_sound g b s

theorem expand_append (a b : List Batch) : expand (a++b) = expand a ++ expand b := by
  induction a with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append,expand,ih,List.append_assoc]

theorem Link.trans {a b : List Batch} {r s t : Result}
    (ha : Link a r s) (hb : Link b s t) : Link (a++b) r t := by
  intro rest h
  rw [expand_append,List.append_assoc]
  exact ha _ (hb _ h)

theorem Link.done {b : List Batch} {s : Cursor} (h : Link b (.more s) .reached) :
    Pass s (expand b) := by
  have p := h [] (by trivial)
  rw [List.append_nil] at p
  exact p

#print axioms replay_sound
end Check295
