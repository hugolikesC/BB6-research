import writer.Rows

/-! The retained prefix is always a prefix of the full (possibly huge)
queue. A failure to prove a guard or to read a retained entry would make
'produce' fail, so the argument needs no abstract branch outside the run. -/
namespace Bell295.Writer
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 50000
set_option exponentiation.threshold 16384

def Represents (q e : Nat) (s : Control) (Q : List Nat) : Prop :=
  3 ≤ s.n ∧ s.a=fibB (s.n-1) ∧ s.b=fibB s.n ∧
  Q.sum%2=s.p ∧ Band q e Q.sum ∧ ∃ tail, Q=s.front ++ tail

private theorem keepFront (v : Nat) (ts tail extra : List Nat) :
    ∃ ws, v :: (ts ++ tail ++ extra) = (v::ts) ++ ws :=
  ⟨tail ++ extra,by simp⟩

theorem next_sound {q e : Nat} {s t : Control} {Q : List Nat} {bs : List Batch}
    (hs : Represents q e s Q) (h : s.next = some (t,bs)) :
    ∃ vs Q' f, Writes ⟨s.n,Q,s.x⟩ vs ⟨t.n,Q',t.x⟩ ∧
      Matches q margin e (expand bs) vs f ∧ Represents q f t Q' := by
  rcases s with ⟨n,a,b,x,p,front⟩
  simp only [Represents] at hs
  obtain ⟨hn,rfl,rfl,hp,hq,tail,rfl⟩ := hs
  simp only [Control.next] at h
  split at h
  case isFalse => contradiction
  rename_i bound
  split at h
  next up =>
    cases h
    obtain ⟨m,su,pa⟩ := bound_up hq hp (by omega : 2≤x) up.2
    refine ⟨_,_,_,writeOne (.up n x _ (by omega) up.1),m,?_,?_,?_,pa,su,?_⟩
    · dsimp; omega
    · simp
    · simp only [nextF hn]; omega
    · exact ⟨_,List.append_assoc _ _ _⟩
  split at h
  next pair =>
    cases h
    obtain ⟨vs,ws,ms,band,pa⟩ :=
      first_pair ((fibB n-x)/2) hq hp bound (by omega) pair.1 (by omega)
    exact ⟨_,_,_,ws,ms,hn,rfl,rfl,pa,band,_,List.append_assoc _ _ _⟩
  cases front with
  | nil => contradiction
  | cons v ts =>
    simp only [List.cons_append] at hp hq ⊢
    simp only [← nextZ hn] at h
    have boundz : fibB (n+2) ≤ margin := by rw [nextZ hn]; omega
    split at h
    next take =>
      rcases take with ⟨rfl,hv⟩
      cases h
      obtain ⟨m,su,pa⟩ := bound_take hq hp hv boundz
      exact ⟨_,_,_,writeOne (.take n v _ (by omega)),m,hn,rfl,rfl,pa,su,_,List.append_assoc _ _ _⟩
    split at h
    case isFalse => contradiction
    rename_i one
    subst x
    split at h
    next small =>
      cases h
      obtain ⟨m,su,pa⟩ := bound_small hq hp hn small bound
      refine ⟨_,_,_,writeOne (.small n v _ hn small),m,hn,rfl,rfl,pa,su,?_⟩
      exact keepFront _ _ _ _
    split at h
    next mid =>
      cases h
      obtain ⟨m,su,pa⟩ := bound_mid hq hp hn mid.1 mid.2 bound
      refine ⟨_,_,_,writeOne (.mid n v _ hn mid.1 mid.2),m,hn,rfl,rfl,pa,su,?_⟩
      exact keepFront _ _ _ _
    split at h
    next large =>
      cases h
      obtain ⟨m,su,pa⟩ := bound_large hq hp hn large.1 large.2 bound
      refine ⟨_,_,_,writeOne (.large n v _ hn large.1 large.2),m,hn,rfl,rfl,pa,su,?_⟩
      exact keepFront _ _ _ _
    contradiction

theorem produce_sound {q e k : Nat} {s : Control} {Q : List Nat} {bs : List Batch}
    (hs : Represents q e s Q) (h : produce k s = some bs) :
    ∃ vs t f, Writes ⟨s.n,Q,s.x⟩ vs t ∧ Matches q margin e (expand bs) vs f := by
  induction k generalizing e s Q bs with
  | zero =>
    simp only [produce,Option.some.injEq] at h
    subst bs
    exact ⟨_,_,_,.done _,.nil _⟩
  | succ k ih =>
    rw [produce] at h
    cases g : s.next with
    | none => rw [g] at h; contradiction
    | some ans =>
      rcases ans with ⟨r,as⟩
      rw [g] at h
      obtain ⟨vs,Q',f,path,ms,hr⟩ := next_sound hs g
      change (produce k r).bind (fun cs => some (as ++ cs)) = some bs at h
      cases g' : produce k r with
      | none => rw [g'] at h; contradiction
      | some cs =>
        rw [g'] at h
        cases h
        obtain ⟨ws,u,l,steps,mt⟩ := ih hr g'
        refine ⟨vs++ws,u,l,concat path steps,?_⟩
        rw [expand_cat]
        exact chain ms mt

end Bell295.Writer
