/-
  collatz/ZeroRegimentLift.lean
  Semi-Conjugacy & Upward Fiber Lift over Classical Peano Collatz
  Zero-Dependency Lean 4 (v4.14.0), Init-only
  Author: James Dean (JackyReaps)
-/

import CollatzStatement

namespace ZeroRegimentLift

open CollatzStatement

def val2Aux : Nat → Nat → Nat
  | 0,     _ => 0
  | _,     0 => 0
  | k + 1, n =>
    if n % 2 = 0 then 1 + val2Aux k (n / 2) else 0

def val2 (n : Nat) : Nat := val2Aux n n

theorem val2Aux_eq_of_le :
    ∀ (k₁ k₂ n : Nat), n ≤ k₁ → n ≤ k₂ → val2Aux k₁ n = val2Aux k₂ n := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ n hn1 _
    have hn0 : n = 0 := by omega
    subst hn0
    cases k₂ <;> rfl
  | succ k₁ ih =>
    intro k₂ n hn1 hn2
    cases k₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0
      rfl
    | succ k₂ =>
      cases n with
      | zero => rfl
      | succ d =>
        simp only [val2Aux]
        split
        · congr 1
          exact ih k₂ ((d + 1) / 2) (by omega) (by omega)
        · rfl

theorem val2_of_odd (n : Nat) (hodd : n % 2 = 1) : val2 n = 0 := by
  cases n with
  | zero => omega
  | succ d =>
    change val2Aux (d + 1) (d + 1) = 0
    have h : val2Aux (Nat.succ d) (d + 1) =
        (if (d + 1) % 2 = 0 then 1 + val2Aux d ((d + 1) / 2) else 0) := rfl
    rw [h, if_neg (by omega)]

theorem val2_two_mul (m : Nat) (hm : 1 ≤ m) :
    val2 (2 * m) = 1 + val2 m := by
  cases m with
  | zero => omega
  | succ d =>
    have hpos : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
    change val2Aux (2 * (d + 1)) (2 * (d + 1)) = 1 + val2Aux (d + 1) (d + 1)
    rw [hpos]
    have hbody : val2Aux (Nat.succ (2 * d + 1)) ((2 * d + 1) + 1) =
        (if ((2 * d + 1) + 1) % 2 = 0 then
          1 + val2Aux (2 * d + 1) (((2 * d + 1) + 1) / 2) else 0) := rfl
    rw [hbody, if_pos (by omega)]
    have hdiv : ((2 * d + 1) + 1) / 2 = d + 1 := by omega
    rw [hdiv]
    congr 1
    exact val2Aux_eq_of_le (2 * d + 1) (d + 1) (d + 1) (by omega) (Nat.le_refl _)

theorem val2_three_mul (y : Nat) : val2 (3 * y) = val2 y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    cases y with
    | zero => rfl
    | succ d =>
      by_cases heven : (d + 1) % 2 = 0
      · have hy_half_pos : 1 ≤ (d + 1) / 2 := by omega
        have h3_half_pos : 1 ≤ 3 * ((d + 1) / 2) := by omega
        have hy_eq : d + 1 = 2 * ((d + 1) / 2) := by omega
        have h3y_eq : 3 * (d + 1) = 2 * (3 * ((d + 1) / 2)) := by omega
        have hlt : (d + 1) / 2 < d + 1 := by omega
        rw [h3y_eq, val2_two_mul _ h3_half_pos]
        have hhalf_id : (2 * ((d + 1) / 2)) / 2 = (d + 1) / 2 :=
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)
        have hrhs : val2 (d + 1) = 1 + val2 ((d + 1) / 2) := by
          rw [hy_eq, val2_two_mul _ hy_half_pos, hhalf_id]
        rw [hrhs, ih ((d + 1) / 2) hlt]
      · have hodd : (d + 1) % 2 = 1 := by omega
        have h3odd : (3 * (d + 1)) % 2 = 1 := by omega
        rw [val2_of_odd _ h3odd, val2_of_odd _ hodd]
structure LiftedState where
  val        : Nat
  pos        : 1 ≤ val
  streakFuel : Nat
  fuel_spec  : streakFuel = val2 (val + 1) - 1

def proj (x : LiftedState) : Nat := x.val

def lift (n : Nat) (hn : 1 ≤ n) : LiftedState where
  val        := n
  pos        := hn
  streakFuel := val2 (n + 1) - 1
  fuel_spec  := rfl

theorem proj_lift (n : Nat) (hn : 1 ≤ n) : proj (lift n hn) = n := rfl

def ZRStep (x : LiftedState) : LiftedState where
  val        := classicalCollatz x.val
  pos        := classicalCollatz_pos x.val x.pos
  streakFuel := val2 (classicalCollatz x.val + 1) - 1
  fuel_spec  := rfl

theorem proj_ZRStep_commutes (x : LiftedState) :
    proj (ZRStep x) = classicalCollatz (proj x) := rfl

def iterateLS (f : LiftedState → LiftedState) : Nat → LiftedState → LiftedState
  | 0,     x => x
  | k + 1, x => iterateLS f k (f x)

theorem iterateLS_zero (f : LiftedState → LiftedState) (x : LiftedState) :
    iterateLS f 0 x = x := rfl

theorem iterateLS_succ (f : LiftedState → LiftedState) (k : Nat) (x : LiftedState) :
    iterateLS f (k + 1) x = iterateLS f k (f x) := rfl

theorem iterateLS_add (f : LiftedState → LiftedState) (a b : Nat) (x : LiftedState) :
    iterateLS f (a + b) x = iterateLS f b (iterateLS f a x) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add, iterateLS_zero]
  | succ a ih => rw [Nat.succ_add, iterateLS_succ, iterateLS_succ, ih]

theorem proj_iterate_commutes (k : Nat) (x : LiftedState) :
    proj (iterateLS ZRStep k x) = iterate classicalCollatz k (proj x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterateLS_succ, iterate_succ, ih (ZRStep x), proj_ZRStep_commutes]

theorem one_le_streakFuel_of_mod4_eq_three (x : LiftedState) (hmod : x.val % 4 = 3) :
    1 ≤ x.streakFuel := by
  have hdiv4 : x.val + 1 = 2 * (2 * ((x.val + 1) / 4)) := by omega
  have hq_pos : 1 ≤ (x.val + 1) / 4 := by omega
  have h2q_pos : 1 ≤ 2 * ((x.val + 1) / 4) := by omega
  rw [x.fuel_spec, hdiv4, val2_two_mul _ h2q_pos, val2_two_mul _ hq_pos]
  omega

theorem streakFuel_burns_on_three_mod4 (x : LiftedState) (hmod : x.val % 4 = 3) :
    (ZRStep (ZRStep x)).streakFuel + 1 = x.streakFuel := by
  have hstep1 : classicalCollatz x.val = 3 * x.val + 1 := by
    unfold classicalCollatz; rw [if_neg (by omega)]
  have hstep2 : classicalCollatz (3 * x.val + 1) = (3 * x.val + 1) / 2 := by
    unfold classicalCollatz; rw [if_pos (by omega)]
  have hval : (ZRStep (ZRStep x)).val = (3 * x.val + 1) / 2 := by
    change classicalCollatz (classicalCollatz x.val) = _
    rw [hstep1, hstep2]
  have hsucc_eq : (3 * x.val + 1) / 2 + 1 = 3 * ((x.val + 1) / 2) := by omega
  have hhalf_pos : 1 ≤ (x.val + 1) / 2 := by omega
  have hdiv2 : x.val + 1 = 2 * ((x.val + 1) / 2) := by omega
  have hhalf_id : (2 * ((x.val + 1) / 2)) / 2 = (x.val + 1) / 2 :=
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)
  have hval2_n1 : val2 (x.val + 1) = 1 + val2 ((x.val + 1) / 2) := by
    rw [hdiv2, val2_two_mul _ hhalf_pos, hhalf_id]
  have hfuel_pos := one_le_streakFuel_of_mod4_eq_three x hmod
  have hLHS : (ZRStep (ZRStep x)).streakFuel =
      val2 ((x.val + 1) / 2) - 1 := by
    rw [(ZRStep (ZRStep x)).fuel_spec, hval, hsucc_eq, val2_three_mul]
  have hRHS : x.streakFuel = val2 ((x.val + 1) / 2) := by
    have h : val2 (x.val + 1) - 1 = (1 + val2 ((x.val + 1) / 2)) - 1 := by
      rw [hval2_n1]
    rw [x.fuel_spec, h]
    omega
  rw [hLHS, hRHS]
  have ha : 1 ≤ val2 ((x.val + 1) / 2) := by omega
  exact Nat.sub_add_cancel ha
theorem streakFuel_zero_iff_one_mod4_of_odd (x : LiftedState) (hodd : x.val % 2 = 1) :
    x.streakFuel = 0 ↔ x.val % 4 = 1 := by
  constructor
  · intro hzero
    by_cases h3 : x.val % 4 = 3
    · have h1 := one_le_streakFuel_of_mod4_eq_three x h3
      omega
    · omega
  · intro h1
    have hhalf_odd : ((x.val + 1) / 2) % 2 = 1 := by omega
    have hhalf_pos : 1 ≤ (x.val + 1) / 2 := by omega
    have hdiv2 : x.val + 1 = 2 * ((x.val + 1) / 2) := by omega
    have hhalf_id : (2 * ((x.val + 1) / 2)) / 2 = (x.val + 1) / 2 :=
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)
    have hval2 : val2 (x.val + 1) = 1 + val2 ((x.val + 1) / 2) := by
      rw [hdiv2, val2_two_mul _ hhalf_pos, hhalf_id]
    have hhalf0 : val2 ((x.val + 1) / 2) = 0 := val2_of_odd _ hhalf_odd
    rw [x.fuel_spec, hval2, hhalf0]

theorem streakFuel_burns_to_one_mod4 :
    ∀ (m : Nat) (x : LiftedState),
      x.val % 2 = 1 → x.streakFuel = m →
      (iterateLS ZRStep (2 * m) x).val % 4 = 1 ∧
      (iterateLS ZRStep (2 * m) x).streakFuel = 0 := by
  intro m
  induction m with
  | zero =>
    intro x hodd hfuel
    simp only [Nat.mul_zero, iterateLS_zero]
    refine ⟨?_, hfuel⟩
    exact (streakFuel_zero_iff_one_mod4_of_odd x hodd).mp hfuel
  | succ m ih =>
    intro x hodd hfuel
    have h3 : x.val % 4 = 3 := by
      by_cases h1 : x.val % 4 = 1
      · have h0 := (streakFuel_zero_iff_one_mod4_of_odd x hodd).mpr h1
        omega
      · omega
    have hburn := streakFuel_burns_on_three_mod4 x h3
    have hfuel' : (ZRStep (ZRStep x)).streakFuel = m := by omega
    have hval : (ZRStep (ZRStep x)).val = (3 * x.val + 1) / 2 := by
      have h1 : classicalCollatz x.val = 3 * x.val + 1 := by
        unfold classicalCollatz; rw [if_neg (by omega)]
      have h2 : classicalCollatz (3 * x.val + 1) = (3 * x.val + 1) / 2 := by
        unfold classicalCollatz; rw [if_pos (by omega)]
      change classicalCollatz (classicalCollatz x.val) = _
      rw [h1, h2]
    have hodd' : (ZRStep (ZRStep x)).val % 2 = 1 := by omega
    have hstep_eq : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [hstep_eq, iterateLS_add]
    have h2steps : iterateLS ZRStep 2 x = ZRStep (ZRStep x) := by
      rw [show (2 : Nat) = 1 + 1 from rfl, iterateLS_add,
          iterateLS_succ, iterateLS_succ, iterateLS_zero, iterateLS_zero]
    rw [h2steps]
    exact ih (ZRStep (ZRStep x)) hodd' hfuel'

theorem iterate_classicalCollatz_two_pow_mul :
    ∀ (k y : Nat), 1 ≤ y →
      iterate classicalCollatz k (2 ^ k * y) = y := by
  intro k
  induction k with
  | zero =>
    intro y _
    simp [iterate_zero]
  | succ k ih =>
    intro y hy
    have hpow : 2 ^ (k + 1) * y = 2 * (2 ^ k * y) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have heven : (2 ^ (k + 1) * y) % 2 = 0 := by
      rw [hpow]; omega
    have hhalf : (2 ^ (k + 1) * y) / 2 = 2 ^ k * y := by
      rw [hpow]; exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)
    rw [iterate_succ]
    have hstep : classicalCollatz (2 ^ (k + 1) * y) = 2 ^ k * y := by
      unfold classicalCollatz
      rw [if_pos heven, hhalf]
    rw [hstep]
    exact ih y hy

theorem syracuse_eq_proj_ZRStep_block
    (n s : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) (hs_pos : 1 ≤ s)
    (hspec : 2 ^ (val2 (3 * n + 1)) * s = 3 * n + 1) :
    proj (iterateLS ZRStep (1 + val2 (3 * n + 1)) (lift n hn)) = s := by
  rw [proj_iterate_commutes, proj_lift]
  have h1 : 1 + val2 (3 * n + 1) = val2 (3 * n + 1) + 1 := by omega
  rw [h1, iterate_succ]
  have hstep1 : classicalCollatz n = 3 * n + 1 := by
    unfold classicalCollatz
    rw [if_neg (by omega)]
  rw [hstep1]
  refine Eq.trans ?_ (iterate_classicalCollatz_two_pow_mul (val2 (3 * n + 1)) s hs_pos)
  apply congrArg (fun t => iterate classicalCollatz (val2 (3 * n + 1)) t)
  exact hspec.symm

theorem standardCollatz_of_lifted_termination
    (h_zr_term : ∀ x : LiftedState, ∃ k : Nat, proj (iterateLS ZRStep k x) = 1) :
    StandardCollatzStatement := by
  intro n hn
  obtain ⟨k, hk⟩ := h_zr_term (lift n hn)
  refine ⟨k, ?_⟩
  have hcomm := proj_iterate_commutes k (lift n hn)
  rw [proj_lift] at hcomm
  rw [← hcomm, hk]
theorem pigeonhole_bounded :
    ∀ (B : Nat) (f : Nat → Nat),
      (∀ i : Nat, i ≤ B → f i < B) →
      ∃ i j : Nat, i < j ∧ j ≤ B ∧ f i = f j := by
  intro B
  induction B with
  | zero =>
    intro f hf
    exact absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | succ n ih =>
    intro f hf
    by_cases hcoll : ∃ i ≤ n, f i = f (n + 1)
    · obtain ⟨i, hi, heq⟩ := hcoll
      exact ⟨i, n + 1, Nat.lt_succ_of_le hi, Nat.le_refl _, heq⟩
    · let target := f (n + 1)
      let g : Nat → Nat := fun i =>
        let v := f i
        if v < target then v else v - 1
      have hg : ∀ i ≤ n, g i < n := by
        intro i hi
        dsimp [g]
        have hfi := hf i (Nat.le_trans hi (Nat.le_succ n))
        have hne : f i ≠ target := fun h => hcoll ⟨i, hi, h⟩
        have ht := hf (n + 1) (Nat.le_refl _)
        split
        · next hlt => omega
        · next hge => omega
      obtain ⟨i, j, hij, hj, heq⟩ := ih g hg
      refine ⟨i, j, hij, Nat.le_succ_of_le hj, ?_⟩
      dsimp [g] at heq
      have hfi' := hf i (by omega)
      have hfj' := hf j (by omega)
      have ht := hf (n + 1) (Nat.le_refl _)
      have hne_i : f i ≠ target := fun h => hcoll ⟨i, by omega, h⟩
      have hne_j : f j ≠ target := fun h => hcoll ⟨j, by omega, h⟩
      split at heq
      · next hi_lt =>
        split at heq
        · next hj_lt => exact heq
        · next hj_ge => omega
      · next hi_ge =>
        split at heq
        · next hj_lt => omega
        · next hj_ge =>
          have hi1 : 1 ≤ f i := by omega
          have hj1 : 1 ≤ f j := by omega
          exact Nat.pred_inj hi1 hj1 heq

theorem hits_one_of_repeat
    (x : LiftedState) (i j : Nat) (hij : i < j)
    (hrep : proj (iterateLS ZRStep i x) = proj (iterateLS ZRStep j x))
    (hNoCycle : ∀ (y : LiftedState) (p : Nat), 1 ≤ p →
      proj (iterateLS ZRStep p y) = proj y → proj y = 1) :
    ∃ k : Nat, proj (iterateLS ZRStep k x) = 1 := by
  let p := j - i
  have hp1 : 1 ≤ p := by omega
  have hj_eq : i + p = j := by omega
  have hiter_eq :
      proj (iterateLS ZRStep p (iterateLS ZRStep i x)) =
      proj (iterateLS ZRStep i x) := by
    rw [← iterateLS_add, hj_eq]
    exact hrep.symm
  exact ⟨i, hNoCycle (iterateLS ZRStep i x) p hp1 hiter_eq⟩

theorem standardCollatz_of_shell_confinement
    (hConfined : ∀ x : LiftedState, ∃ B : Nat, ∀ k : Nat, proj (iterateLS ZRStep k x) < B)
    (hNoCycle : ∀ (y : LiftedState) (p : Nat), 1 ≤ p →
      proj (iterateLS ZRStep p y) = proj y → proj y = 1) :
    StandardCollatzStatement := by
  apply standardCollatz_of_lifted_termination
  intro x
  obtain ⟨B, hB⟩ := hConfined x
  obtain ⟨i, j, hij, _, hrep⟩ :=
    pigeonhole_bounded B (fun k => proj (iterateLS ZRStep k x)) (fun k _ => hB k)
  exact hits_one_of_repeat x i j hij hrep hNoCycle

#print axioms pigeonhole_bounded
#print axioms hits_one_of_repeat
#print axioms standardCollatz_of_shell_confinement

end ZeroRegimentLift