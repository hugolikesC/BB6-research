import gscore.Residues
import gscore.SumValue

/-!
Evaluating the small writer program modulo a power of two. Maintain
49 times both sums. This avoids division and every unbounded shift.
-/
namespace Bell295.ExactSum
open Writer
set_option autoImplicit false
set_option maxHeartbeats 1000000

def liveMod (d : Nat) (p : Packet) (x : Nat) : Nat :=
  ((if p.bits<d then 2^p.bits else 0) * (x+p.inner) + p.plus +
    (2^d-p.minus%2^d)) % 2^d

def newMod (d : Nat) (p : Packet) (x y : Nat) : Nat :=
  (y + 49*p.removed + (2^d-(x+49*p.raised)%2^d)) % 2^d

def evalMod (d : Nat) : List Packet → Nat → Nat × Nat
| [],x => (x,0)
| p::ps,x =>
    let y := liveMod d p x
    let z := evalMod d ps y
    (z.1,(newMod d p x y + z.2)%2^d)

theorem Accounts.residue {p : Packet} {q r x d : Nat} {E : List Nat}
    (h : Accounts p q r E) (old : EqM (2^d) x (49*q)) :
    EqM (2^d) (liveMod d p x) (49*r) ∧
    EqM (2^d) (newMod d p x (liveMod d p x)) (49*E.sum) := by
  have pos : 0 < (2:Nat)^d := Nat.pow_pos (by decide)
  have scale := ((EqM.shift d p.bits).mul (old.add (EqM.self _ p.inner))).add
    (EqM.self _ p.plus)
  have a := (scale.cut (EqM.self _ p.minus) pos h.scales).reduce
  refine ⟨a,?_⟩
  have len := h.adds
  exact ((a.add (EqM.self _ (49*p.removed))).cut
    (old.add (EqM.self _ (49*p.raised))) pos (e:=49*E.sum) (by omega)).reduce

theorem plan_mod {k : Nat} {s t : Control} {Q : List Nat} {ps : List Packet}
    (d x : Nat) (hs : Aligned s Q) (h : plan k s = some (t,ps))
    (old : EqM (2^d) x (49*Q.sum)) :
    EqM (2^d) (evalMod d ps x).1 (49*(eval ps Q.sum).1) ∧
    EqM (2^d) (evalMod d ps x).2 (49*(eval ps Q.sum).2) := by
  induction k generalizing s Q ps x with
  | zero =>
    simp only [plan,Option.some.injEq] at h
    cases h
    exact ⟨old,rfl⟩
  | succ k ih =>
    rw [plan] at h
    cases g : choose s with
    | none => rw [g] at h; contradiction
    | some ans =>
      rcases ans with ⟨r,p⟩
      rw [g] at h
      obtain ⟨E,R,_,acc,hr⟩ := choose_ok hs g
      change (plan k r).bind (fun z => some (z.1,p::z.2)) = some (t,ps) at h
      cases g' : plan k r with
      | none => rw [g'] at h; contradiction
      | some rest =>
        rcases rest with ⟨u,xs⟩
        rw [g'] at h
        cases h
        obtain ⟨a,b⟩ := acc.residue old
        obtain ⟨upd,hout⟩ := acc.update
        obtain ⟨final,tail⟩ := ih _ hr g' a
        simp only [evalMod,eval,upd,hout,Nat.mul_add 49 E.sum]
        exact ⟨final,(b.add tail).reduce⟩

end Bell295.ExactSum

namespace Check295.Exact
open Bell295 Bell295.ExactSum Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000
set_option exponentiation.threshold 8192

def addLast (d b x : Nat) :=
  3*x + (2^d - (49*(b+1))%2^d)

def totalModFor (d : Nat) (p : Control × List Packet) :=
  let y := evalMod d p.2 ((49*baseSum)%2^d)
  (49*(seed.Q.sum + warmOutputs.sum) + (y.2 + addLast d p.1.b y.1))%2^d

def totalMod (d : Nat) := totalModFor d code

private theorem last_cost {s : Control} {Q : List Nat}
    (h : Aligned s Q) (good : FinalPair s) : s.b+1 ≤ 3*Q.sum := by
  obtain ⟨_,_,_,tail,rfl⟩ := h
  have ne := good.2.2.1
  have big := good.2.2.2.1
  cases g : s.front with
  | nil => exact False.elim (ne g)
  | cons v vs =>
    simp only [List.cons_append,List.sum_cons]
    change 2*s.b+s.a+4+1 ≤ s.front.headD 0 at big
    rw [g,List.headD_cons] at big
    omega

private theorem addLast_ok {b d x S : Nat}
    (h : EqM (2^d) x (49*S)) (safe : b+1 ≤ 3*S) :
    EqM (2^d) (addLast d b x) (49*(3*S-b-1)) := by
  exact ((EqM.self _ 3).mul h).cut (EqM.self _ (49*(b+1)))
    (Nat.pow_pos (by decide)) (by omega)

private theorem combine_last {d b : Nat} {y z : Nat × Nat}
    (h : EqM (2^d) y.1 (49*z.1) ∧ EqM (2^d) y.2 (49*z.2)) (safe : b+1 ≤ 3*z.1) :
    EqM (2^d)
      ((49*(seed.Q.sum + warmOutputs.sum) + (y.2 + addLast d b y.1))%2^d)
      (49*(seed.Q.sum + warmOutputs.sum + (z.2 + (3*z.1-b-1)))) := by
  have l := h.2.add (addLast_ok h.1 safe)
  rw [Nat.mul_add 49 _ (z.2 + _),Nat.mul_add 49 z.2]
  exact ((EqM.self _ _).add l).reduce

private theorem totalModFor_ok (d : Nat) {k : Nat} {p : Control × List Packet}
    (ok : plan k initial = some p) (last : FinalPair p.1) :
    EqM (2^d) (totalModFor d p) (49*totalFor p) := by
  rcases p with ⟨s,ps⟩
  obtain ⟨E,R,_,_,eq,ha⟩ := plan_ok aligned_start ok
  have safe := last_cost ha last
  have mod := plan_mod d _ aligned_start ok (EqM.self (2^d) (49*anchored.Q.sum)).reduce
  rw [anchor_sum] at eq mod
  have low : s.b+1 ≤ 3*(eval ps baseSum).1 := by rw [eq]; exact safe
  exact combine_last mod low

theorem totalMod_ok (d : Nat) : EqM (2^d) (totalMod d) (49*originalTotal) :=
  by
    unfold totalMod originalTotal
    have h : plan 3420 initial = some code := some_getD (initial,[]) program_checked.1
    exact totalModFor_ok d (k:=3420) (p:=code) h program_checked.2.2

#print axioms totalMod_ok
end Check295.Exact
