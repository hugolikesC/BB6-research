import jumps.Replay295
import jumps.Length295

/-!
Recover the *endpoint* of a replay whose result is still `.more`.
The two absorbing outcomes cannot hide an earlier gate in this prefix.
Uses the checked pair acceleration from `jumps.Replay295`.
-/
namespace Check295.Exact
open Bell295 Bell295.Writer
set_option autoImplicit false

inductive Follows : Cursor → List Mark → Cursor → Prop
| nil (s : Cursor) : Follows s [] s
| read {s t : Cursor} {m : Mark} {ms : List Mark}
    (bits : 1 ≤ m.bits ∧ m.bits ≤ 3) (safe : ¬hit m.bits s.t s.y)
    (tail : Follows (tick m.bits m.odd s) ms t) :
    Follows s (m::ms) t

theorem followPairs (u n : Nat) (s : Cursor) {rest : List Mark} {t : Cursor}
    (h : Follows (walk u n s) rest t) : Follows s (pairMarks u n ++ rest) t := by
  induction n generalizing s with
  | zero => exact h
  | succ k ih =>
    rw [walk] at h
    have a := ih _ h
    simp only [pairMarks,List.cons_append]
    exact .read (by change 1 ≤ 2 ∧ 2 ≤ 3; decide) (fun q => (by decide : ¬ 2=3) q.1)
      (.read (by change 1 ≤ 1 ∧ 1 ≤ 3; decide) (fun q => (by decide : ¬ 1=3) q.1) a)

def Finishes : Result → List Mark → Cursor → Prop
| .more c, ms, t => Follows c ms t
| _, _, _ => False

theorem step (g : CompleteWindows) (b : Batch) (r : Result) (rest : List Mark)
    {t : Cursor} (h : Finishes (nextResult b r) rest t) :
    Finishes r (b.marks ++ rest) t := by
  cases r with
  | reached => exact False.elim h
  | error => exact False.elim h
  | more s =>
    cases b with
    | one k u =>
      simp only [nextResult,consume] at h
      split at h
      next valid =>
        split at h
        next stop => exact False.elim h
        next safe => exact Follows.read (s:=s) (m:=⟨k,u⟩) (ms:=rest) valid safe h
      · exact False.elim h
    | pairs n u =>
      simp only [nextResult,consume] at h
      split at h
      · exact False.elim h
      next c ok =>
        change Follows c rest t at h
        rw [fast_correct g _ _ _ _ _ ok] at h
        exact followPairs u n s h

theorem replay_more (g : CompleteWindows) {bs : List Batch} {r : Result} {t : Cursor}
    (h : replay bs r = .more t) : Finishes r (expand bs) t := by
  induction bs generalizing r with
  | nil =>
    change r = .more t at h
    subst r
    exact Follows.nil _
  | cons b bs ih => exact step g b r _ (ih h)

theorem replay_append (xs ys : List Batch) (r : Result) :
    replay (xs ++ ys) r = replay ys (replay xs r) := by
  induction xs generalizing r with
  | nil => rfl
  | cons b bs ih => exact ih (nextResult b r)

theorem link {xs ys : List Batch} {r s t : Result}
    (h : replay xs r = s) (k : replay ys s = t) :
    replay (xs ++ ys) r = t := by rw [replay_append,h,k]

def weight : List Mark → Nat
| [] => 0
| m::ms => m.bits + weight ms

def batchWeight : List Batch → Nat
| [] => 0
| .pairs k _ :: bs => 3*k + batchWeight bs
| .one b _ :: bs => b + batchWeight bs

theorem weight_pair (u k : Nat) (rest : List Mark) :
    weight (pairMarks u k ++ rest) = 3*k + weight rest := by
  induction k with
  | zero => simp [pairMarks]
  | succ k ih => simp only [pairMarks,List.cons_append,weight,ih]; omega

theorem weight_expand (bs : List Batch) : weight (expand bs) = batchWeight bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | one b u =>
      change b + weight (expand bs) = b + batchWeight bs
      rw [ih]
    | pairs k u =>
      change weight (pairMarks u k ++ expand bs) = 3*k + batchWeight bs
      rw [weight_pair, ih]

theorem add_weight {xs ys : List Batch} {a b c : Nat}
    (ha : batchWeight xs = a) (hb : batchWeight ys = b) (sum : a + b = c) :
    batchWeight (xs ++ ys) = c := by
  have append (xs ys : List Batch) : batchWeight (xs ++ ys) = batchWeight xs + batchWeight ys := by
    induction xs with
    | nil => simp [batchWeight]
    | cons x xs ih => cases x <;> simp only [List.cons_append,batchWeight,ih,Nat.add_assoc]
  rw [append,ha,hb,sum]

theorem matches_size {q mg e f : Nat} {ms : List Mark} {vs : List Nat}
    (h : Matches q mg e ms vs f) : vs.length = ms.length ∧ e + weight ms = f := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih =>
    simp only [List.length_cons,weight,ih.1,← Nat.add_assoc,ih.2,and_self]

theorem split_matches {q mg e f : Nat} {ms ns : List Mark} {vs : List Nat}
    (h : Matches q mg e (ms ++ ns) vs f) :
    ∃ xs ys z, vs = xs ++ ys ∧ Matches q mg e ms xs z ∧ Matches q mg z ns ys f := by
  induction ms generalizing e vs with
  | nil => exact ⟨[],vs,e,rfl,.nil _,h⟩
  | cons m ms ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ _ v _ _ c h =>
      obtain ⟨xs,ys,z,hvs,hx,hy⟩ := ih h
      exact ⟨v::xs,ys,z,by rw [hvs,List.cons_append],.cons c hx,hy⟩

end Check295.Exact
