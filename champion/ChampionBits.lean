import ChampionModulo

/-! The low 2^63 - 1 bits of the time and three times the score. -/
namespace Champion
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem lowIdentity (q m n l t s : Nat) (seed : q = W 2) (modulus : m = 2^q)
    (n0 : Cong m (n+1) 0) (l0 : Cong m (l+1) 0)
    (te : Timed t n l)
    (se : let j := 8+1+n+1+l
          3*s = 3*P j + 9*W j + 5*j + 58) :
    Cong m t (6*(q*q)+117*q+34112) ∧ Cong m (3*s) (3*q+281) := by
  let j := 8+1+n+1+l
  have h : 3 ≤ j := by unfold j; omega
  have r : Cong m j 8 := by
    rw [show j = 8+(n+1)+(l+1) by unfold j; omega]
    exact ((Cong.same _ 8).plus n0).plus l0
  obtain ⟨p,p1,e1,v⟩ := lowAtEight q m j seed modulus h r
  have w := W_low q m j seed modulus h
  constructor
  · have d := ((n0.times (Cong.same _ (P 8))).plus
         (l0.times (Cong.same _ (P (8+1+n))))).times (Cong.same _ 12)
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_mul] at d
    have u := ((Cong.same m t).plus d.flip).plus (Cong.same _ 20)
    have c := (Cong.same m 64).plus (n0.times n0) |>.plus l0.minusSquare
    have z := ((((r.scale 73).plus (Cong.same m 318)).plus (l0.scale 20)).plus v)
    have y := (((z.plus (c.times (Cong.same m 10))).plus (p.scale 3)).plus
        (e1.scale 6)).plus (p1.scale 54)
    unfold Timed at te
    dsimp only at te
    rw [te] at u
    have k := (u.chain (Cong.ofEq _ (show _ =
      73*j + 318 + 20*(l+1) + 12*V j + (64+(n+1)*(n+1)+l*l)*10 +
        3*P j + 6*Q (j+1)+54*P (j+1) by unfold j; omega))).chain y
    exact (k.chain (Cong.ofEq m (show _ = (6*(q*q)+117*q+34112)+20 by omega))).cancel
  · have z := ((p.scale 3).plus (w.scale 9)).plus (r.scale 5) |>.plus (Cong.same m 58)
    have y : 3*s + 9 = 3*P j + 9*(W j+1) + 5*j + 58 := by
      dsimp only at se
      unfold j
      omega
    exact (((Cong.ofEq _ y).chain z).chain (Cong.ofEq _ (show _ = (3*q+281)+9 by omega))).cancel

theorem growthOfA (w : Tape) (s j : Nat) (e : s = W j) :
    W (j+val w) ≤ a w s := by
  have f := phase_growth w s j e
  have p : P j + W (j + val w) ≤ P (j+1+val w) := by
    have h (n : Nat) : P j ≤ P (j+n) := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        rw [←Nat.add_assoc, P]
        omega
    rw [show j+1+val w = j+val w+1 by omega, P.eq_2 (j+val w)]
    exact Nat.add_le_add_right (h _) _
  unfold a
  omega

theorem lowCounter (w : Tape) (s j q m : Nat) (seed : q = W 2) (modulus : m = 2^q)
    (e : s = W j) (h : 2 ≤ j + val w) : Cong m (val (next w s)+1) 0 := by
  have b := Nat.le_trans (W_mono 2 _ h) (growthOfA w s j e)
  obtain ⟨v,_,_⟩ := resetWord_info w.length (a w s)
  rw [next, v, modulus, seed]
  exact Cong.existsDiv (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ b) _)

theorem lowPair (w : Tape) (s q m : Nat) (seed : q = W 2) (modulus : m = 2^q)
    (e : s = W 0) (h : val w = 7) :
    Cong m (val (next w s) + 1) 0 ∧
    Cong m (val (next (next w s) (phase w s).b) + 1) 0 := by
  have b := (phase_growth w s 0 e).1
  exact ⟨lowCounter w s 0 q m seed modulus e (by omega),
    lowCounter _ _ _ q m seed modulus b (by omega)⟩

scoped notation "Qbit" => ((2:Nat)^63-1)
scoped notation "Mbit" => ((2:Nat)^Qbit)

theorem lowUniversal (q m : Nat) (seed : q = W 2) (modulus : m = 2^q) :
    Cong m runtime6 (6*(q*q)+117*q+34112) ∧
    Cong m (3*ones6) (3*q+281) :=
  lowIdentity q m _ _ _ _ seed modulus
    (lowPair w₀ s₀ q m seed modulus rfl rfl).1
    (lowPair w₀ s₀ q m seed modulus rfl rfl).2 timeSums scoreSums

theorem bitCongruences :
    Cong Mbit runtime6 (6*(Qbit*Qbit)+117*Qbit+34112) ∧
    Cong Mbit (3*ones6) (3*Qbit+281) :=
  lowUniversal Qbit Mbit rfl (Eq.refl _)

theorem residuesSmall (m x y : Nat) (h : 2^129 ≤ m)
    (t : Cong m x (6*(Qbit*Qbit)+117*Qbit+34112))
    (s : Cong m y (3*Qbit+281)) :
    x%m = 510423550381407696163515975017403811025 ∧
    y%m = 27670116110564327702 := by
  have a : 6*(Qbit*Qbit)+117*Qbit+34112 < 2^129 := by decide
  have b : 3*Qbit+281 < 2^129 := by decide
  unfold Cong at *
  rw [t,s,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a h),Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b h)]
  exact ⟨rfl,rfl⟩

theorem bitResidues :
    runtime6 % Mbit = 510423550381407696163515975017403811025 ∧
    (3*ones6) % Mbit = 27670116110564327702 :=
  residuesSmall Mbit runtime6 (3*ones6)
    (Nat.pow_le_pow_right (n := 2) (by decide) (show 129 ≤ Qbit by decide))
    bitCongruences.1 bitCongruences.2

#print axioms bitResidues
end Champion
