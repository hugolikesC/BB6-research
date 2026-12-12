import score.Prefix295

/-!
A position-weighted queue sum bounds the future cost of a take. The
oldest entry has weight one in `2*age Q / capacity Q`. At a take it
leaves the list and moves to the register. No two consecutive rows can
both be takes, so a factor of 3/2 on the row ready to take will suffice.
-/
namespace Bell295.Aging
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def capacity (Q : List Nat) : Nat := 2^Q.length
def age (Q : List Nat) : Nat := Q.foldl (fun a v => 2*a+v) 0

theorem cap_pos (Q : List Nat) : 0 < capacity Q := Nat.pow_pos (by decide)
theorem cap_cons (v : Nat) (Q : List Nat) :
    capacity (v::Q) = 2*capacity Q := by
  simp only [capacity,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem cap_append (Q R : List Nat) :
    capacity (Q ++ R) = capacity R * capacity Q := by
  simp only [capacity,List.length_append,Nat.pow_add,Nat.mul_comm]

theorem age_aux (Q : List Nat) (b : Nat) :
    Q.foldl (fun a v => 2*a+v) b = capacity Q*b + age Q := by
  induction Q generalizing b with
  | nil => simp [capacity,age]
  | cons v Q ih =>
    have h : age (v::Q) = Q.foldl (fun a v => 2*a+v) v := by simp [age]
    rw [List.foldl_cons,h,ih,ih,cap_cons,Nat.mul_add,← Nat.mul_assoc (capacity Q) 2,
        Nat.mul_comm (capacity Q) 2,Nat.add_assoc]

theorem age_cons (v : Nat) (Q : List Nat) :
    age (v::Q) = capacity Q*v + age Q := by
  simpa only [age,List.foldl_cons,Nat.mul_zero,Nat.zero_add] using age_aux Q v

theorem age_append (Q R : List Nat) :
    age (Q ++ R) = capacity R*age Q + age R := by
  unfold age
  rw [List.foldl_append]
  exact age_aux _ _

theorem age_bound (Q : List Nat) : age Q ≤ capacity Q * Q.sum := by
  induction Q with
  | nil => simp [age]
  | cons v Q ih =>
    rw [age_cons,cap_cons,List.sum_cons,Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc]
    omega

def charge (s : Queue) : Nat :=
  capacity s.Q * (register s + s.Q.length + 100) + 2*age s.Q

def energy (s : Queue) : Nat := charge s + 1024*s.Q.sum

def pace (s : Queue) : Nat := if s.x = fibB s.n + 1 then 3 else 2

theorem pace_bounds (s : Queue) : 2 ≤ pace s ∧ pace s ≤ 3 := by
  unfold pace
  split <;> decide

/-- `a` is the capacity multiplier, and `m` is the sum multiplier. -/
structure Growth (s t : Queue) (m a : Nat) : Prop where
  pos : 1 ≤ a
  cap : capacity t.Q = a * capacity s.Q
  ratio : 4*pace t ≤ 3*a*pace s
  top : t.Q.sum ≤ m*(s.Q.sum + 4*register s)
  loss : ∃ v, m*s.Q.sum ≤ t.Q.sum + m*(4*register s) + v ∧ capacity s.Q*v ≤ 2*age s.Q
  fee : charge t ≤ m*(charge s + 8*capacity s.Q) + 32*t.Q.sum

private theorem pushed {s t : Queue} {R E : List Nat} {m : Nat}
    (app : t.Q = R ++ E) (len : R.length = s.Q.length)
    (old : 2*age R ≤ 2*age s.Q + capacity s.Q)
    (nxt : register t ≤ register s + 3)
    (small : E.length ≤ 4) (le : capacity E ≤ m) :
    charge t ≤ m*(charge s + 8*capacity s.Q) + 32*t.Q.sum := by
  have hr : capacity R = capacity s.Q := by simp only [capacity,len]
  have ht : t.Q.length ≤ s.Q.length+4 := by
    rw [app,List.length_append,len]
    omega
  have sum : E.sum ≤ t.Q.sum := by
    rw [app,raw_sum_append]
    omega
  have cap : capacity E ≤ 16 := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) small
  have new : 2*age E ≤ 32*t.Q.sum := by
    have u := Nat.le_trans (age_bound E) (Nat.mul_le_mul cap sum)
    omega
  have reg := Nat.mul_le_mul_left (capacity s.Q)
    (show register t + t.Q.length + 100 ≤ register s + s.Q.length + 100 + 7 by omega)
  rw [Nat.mul_add (capacity s.Q) (register s+s.Q.length+100) 7] at reg
  have h : capacity s.Q*(register t + t.Q.length + 100) + 2*age R ≤
      charge s + 8*capacity s.Q := by
    unfold charge
    omega
  have mult := Nat.mul_le_mul le h
  have gain : charge t = capacity E *
        (capacity s.Q*(register t + t.Q.length + 100) + 2*age R) + 2*age E := by
    have h1 : capacity t.Q = capacity E * capacity s.Q := by rw [app,cap_append,hr]
    have h2 : age t.Q = capacity E * age R + age E := by rw [app,age_append]
    rw [charge,h1,h2,Nat.mul_assoc,Nat.mul_add 2,Nat.mul_add (capacity E),
        ← Nat.mul_assoc 2 (capacity E),Nat.mul_comm 2 (capacity E),
        Nat.mul_assoc (capacity E) 2]
    simp only [Nat.add_assoc]
  rw [gain]
  exact Nat.add_le_add mult new

private theorem appended {s t : Queue} {R E : List Nat} {m : Nat}
    (app : t.Q = R ++ E) (len : R.length = s.Q.length)
    (old : 2*age R ≤ 2*age s.Q + capacity s.Q)
    (nxt : register t ≤ register s + 3) (small : E.length ≤ 4)
    (lo : 2 ≤ capacity E) (le : capacity E ≤ m)
    (top : t.Q.sum ≤ m*(s.Q.sum + 4*register s))
    (bot : m*s.Q.sum ≤ t.Q.sum + m*(4*register s)) :
    Growth s t m (capacity E) := by
  refine ⟨by omega,?_,?_,top,⟨0,by omega,by simp⟩,pushed app len old nxt small le⟩
  · rw [app,cap_append,show capacity R = capacity s.Q by simp only [capacity,len]]
  · have a := pace_bounds t
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 3 lo) (pace_bounds s).1
    omega

private theorem pop_fee (n v : Nat) (Q : List Nat) :
    charge ⟨n,Q ++ [takeV n v Q],v+fibB n+3⟩ ≤
      2*(charge ⟨n,v::Q,fibB n+1⟩ + 8*capacity (v::Q)) + 32*(Q ++ [takeV n v Q]).sum := by
  have cap : capacity [takeV n v Q] = 2 := rfl
  have endage : age [takeV n v Q] = takeV n v Q := by simp [age]
  simp only [charge,register,cap_append,cap_cons,cap,endage,age_append,age_cons,
    List.length_append,List.length_cons,List.length_nil,raw_sum_append,List.sum_cons,
    List.sum_nil,Nat.mul_add,Nat.mul_assoc]
  omega

private theorem plus_one (v : Nat) (Q : List Nat) :
    2*age ((v+1)::Q) ≤ 2*age (v::Q) + capacity (v::Q) := by
  rw [age_cons,age_cons,cap_cons,Nat.mul_add (capacity Q) v 1,Nat.mul_one]
  omega

private theorem predecessor (n : Nat) (hn : 1 ≤ n) :
    fibB (n-1) ≤ fibB (n+1) ∧ fibB n ≤ fibB (n+1) := by
  have h := fibB_succ_gt n
  have h' := fibB_succ_gt (n-1)
  rw [show n-1+1=n by omega] at h'
  omega

theorem growth {s t : Queue} {E : List Nat} (step : Step s E t) :
    ∃ a, Growth s t (2^rowBits E) a := by
  cases step with
  | take n v Q hn =>
    have cap : capacity [takeV n v Q] = 2 := rfl
    have h : fibB (n+2) = fibB (n+1) + fibB n + 2 := rfl
    refine ⟨1,by decide,?_,?_,?_,⟨v,?_,?_⟩,pop_fee n v Q⟩
    · simp only [cap_append,cap_cons,cap,Nat.one_mul]
    · simp only [pace,if_pos rfl,if_neg (by omega : ¬v+fibB n+3=fibB n+1)]
      decide
    · simp only [rowBits,register,raw_sum_append,List.sum_cons,List.sum_nil,takeV]
      omega
    · simp only [rowBits,register,raw_sum_append,List.sum_cons,List.sum_nil,takeV]
      omega
    · simp only [cap_cons,age_cons,Nat.mul_assoc]
      omega
  | up n x Q hn hx =>
    have h : fibB (n+1+1) = fibB (n+1) + fibB n + 2 := rfl
    refine ⟨_,appended (R:=Q) (E:=[upV Q x]) rfl rfl (Nat.le_add_right _ _) ?_
      (by simp) (by simp [capacity]) (by simp [capacity,rowBits]) ?_ ?_⟩
    all_goals
      simp only [register,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,upV]
      omega
  | pair n x Q hn lo hi =>
    have p := predecessor n (by omega)
    refine ⟨_,appended (R:=Q) (E:=[pair1 n x Q,pair2 n x Q]) rfl rfl (Nat.le_add_right _ _) ?_
      (by simp) (by simp [capacity]) (by simp [capacity,rowBits]) ?_ ?_⟩
    all_goals
      simp only [register,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,pair2,pair1]
      omega
  | small n v Q hn hv =>
    have p := predecessor n (by omega)
    refine ⟨_,appended (R:=(v+1)::Q) (E:=[small1 n v Q,small2 n v Q])
      rfl rfl (plus_one v Q) ?_ (by simp) (by simp [capacity]) (by simp [capacity,rowBits]) ?_ ?_⟩
    all_goals
      simp only [register,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,small2,small1]
      omega
  | mid n v Q hn lo hi =>
    have p := predecessor n (by omega)
    have h : fibB (n+2) = fibB (n+1) + fibB n + 2 := rfl
    refine ⟨_,appended (R:=(v+1)::Q) (E:=[enter1 v Q,exit1 n v Q])
      rfl rfl (plus_one v Q) ?_ (by simp) (by simp [capacity]) (by simp [capacity,rowBits]) ?_ ?_⟩
    all_goals
      simp only [register,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,exit1,enter1]
      omega
  | large n v Q hn lo hi =>
    have p := predecessor n (by omega)
    have h : fibB (n+2) = fibB (n+1) + fibB n + 2 := rfl
    refine ⟨_,appended (R:=(v+1)::Q)
      (E:=[enter1 v Q,enter2 n v Q,exit2 n v Q,return2 n v Q])
      rfl rfl (plus_one v Q) ?_ (by simp) (by simp [capacity]) (by simp [capacity,rowBits]) ?_ ?_⟩
    all_goals
      simp only [register,rowBits,raw_sum_append,List.sum_cons,List.sum_nil,
        return2,exit2,enter2,enter1]
      omega

#print axioms growth
end Bell295.Aging
