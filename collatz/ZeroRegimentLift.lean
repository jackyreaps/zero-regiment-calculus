/-
  collatz/ZeroRegimentLift.lean
  Unconditional Shell-Contained Fiber Fuel-Burn (FiberState + streakFuel)
  Zero-Dependency Lean 4 (v4.14.0), Init-only
  Author: James Dean (JackyReaps)

  No hConfined / hNoCycle / h_zr_term / StandardCollatzStatement adapters.
-/

import CollatzStatement
import ZeroRegimentShellLine

namespace ZeroRegimentLift

open CollatzStatement
open ZeroRegimentShellLine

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

structure FiberState where
  val        : Nat
  shell      : Nat
  pos        : 1 ≤ val
  in_shell   : val < 2 ^ shell
  streakFuel : Nat
  fuel_spec  : streakFuel = val2 (val + 1) - 1

def embedFiber (n : Nat) (hn : 1 ≤ n) : FiberState where
  val        := n
  shell      := activeShell n
  pos        := hn
  in_shell   := lt_two_pow_activeShell n hn
  streakFuel := val2 (n + 1) - 1
  fuel_spec  := rfl
theorem classicalCollatz_le_four_mul (n : Nat) (hn : 1 ≤ n) :
    classicalCollatz n ≤ 4 * n := by
  unfold classicalCollatz
  by_cases heven : n % 2 = 0
  · rw [if_pos heven]
    exact Nat.le_trans (Nat.div_le_self n 2) (by omega : n ≤ 4 * n)
  · rw [if_neg heven]
    omega

theorem four_mul_pow_eq (k : Nat) :
    4 * 2 ^ k = 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h := congrArg (fun t => t * 2) ih
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.pow_succ] using h

def fiberStep (x : FiberState) : FiberState where
  val        := classicalCollatz x.val
  shell      := x.shell + 2
  pos        := classicalCollatz_pos x.val x.pos
  in_shell   := by
    have h1 : classicalCollatz x.val ≤ 4 * x.val :=
      classicalCollatz_le_four_mul x.val x.pos
    have h2 : 4 * x.val < 4 * 2 ^ x.shell :=
      Nat.mul_lt_mul_of_pos_left x.in_shell (by decide : 0 < 4)
    have h3 : 4 * 2 ^ x.shell = 2 ^ (x.shell + 2) := four_mul_pow_eq x.shell
    have h4 : classicalCollatz x.val < 4 * 2 ^ x.shell :=
      Nat.lt_of_le_of_lt h1 h2
    exact h3 ▸ h4
  streakFuel := val2 (classicalCollatz x.val + 1) - 1
  fuel_spec  := rfl

def iterateFiber (f : FiberState → FiberState) : Nat → FiberState → FiberState
  | 0,     x => x
  | m + 1, x => iterateFiber f m (f x)

theorem iterateFiber_zero (f : FiberState → FiberState) (x : FiberState) :
    iterateFiber f 0 x = x := rfl

theorem iterateFiber_succ (f : FiberState → FiberState) (m : Nat) (x : FiberState) :
    iterateFiber f (m + 1) x = iterateFiber f m (f x) := rfl

theorem iterateFiber_add (f : FiberState → FiberState) (a b : Nat) (x : FiberState) :
    iterateFiber f (a + b) x = iterateFiber f b (iterateFiber f a x) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add, iterateFiber_zero]
  | succ a ih => rw [Nat.succ_add, iterateFiber_succ, iterateFiber_succ, ih]

theorem one_le_streakFuel_of_mod4_eq_three (x : FiberState) (hmod : x.val % 4 = 3) :
    1 ≤ x.streakFuel := by
  have hdiv4 : x.val + 1 = 2 * (2 * ((x.val + 1) / 4)) := by omega
  have hq_pos : 1 ≤ (x.val + 1) / 4 := by omega
  have h2q_pos : 1 ≤ 2 * ((x.val + 1) / 4) := by omega
  rw [x.fuel_spec, hdiv4, val2_two_mul _ h2q_pos, val2_two_mul _ hq_pos]
  omega

theorem streakFuel_burns_on_three_mod4 (x : FiberState) (hmod : x.val % 4 = 3) :
    (fiberStep (fiberStep x)).streakFuel + 1 = x.streakFuel := by
  have hstep1 : classicalCollatz x.val = 3 * x.val + 1 := by
    unfold classicalCollatz; rw [if_neg (by omega)]
  have hstep2 : classicalCollatz (3 * x.val + 1) = (3 * x.val + 1) / 2 := by
    unfold classicalCollatz; rw [if_pos (by omega)]
  have hval : (fiberStep (fiberStep x)).val = (3 * x.val + 1) / 2 := by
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
  have hLHS : (fiberStep (fiberStep x)).streakFuel =
      val2 ((x.val + 1) / 2) - 1 := by
    rw [(fiberStep (fiberStep x)).fuel_spec, hval, hsucc_eq, val2_three_mul]
  have hRHS : x.streakFuel = val2 ((x.val + 1) / 2) := by
    have h : val2 (x.val + 1) - 1 = (1 + val2 ((x.val + 1) / 2)) - 1 := by
      rw [hval2_n1]
    rw [x.fuel_spec, h]
    omega
  rw [hLHS, hRHS]
  have ha : 1 ≤ val2 ((x.val + 1) / 2) := by omega
  exact Nat.sub_add_cancel ha
theorem streakFuel_zero_iff_one_mod4_of_odd (x : FiberState) (hodd : x.val % 2 = 1) :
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
    ∀ (m : Nat) (x : FiberState),
      x.val % 2 = 1 → x.streakFuel = m →
      (iterateFiber fiberStep (2 * m) x).val % 4 = 1 ∧
      (iterateFiber fiberStep (2 * m) x).streakFuel = 0 := by
  intro m
  induction m with
  | zero =>
    intro x hodd hfuel
    simp only [Nat.mul_zero, iterateFiber_zero]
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
    have hfuel' : (fiberStep (fiberStep x)).streakFuel = m := by omega
    have hodd' : (fiberStep (fiberStep x)).val % 2 = 1 := by
      have h1 : classicalCollatz x.val = 3 * x.val + 1 := by
        unfold classicalCollatz; rw [if_neg (by omega)]
      have h2 : classicalCollatz (3 * x.val + 1) = (3 * x.val + 1) / 2 := by
        unfold classicalCollatz; rw [if_pos (by omega)]
      change classicalCollatz (classicalCollatz x.val) % 2 = 1
      rw [h1, h2]
      omega
    have hstep_eq : 2 * (m + 1) = 2 + 2 * m := by omega
    rw [hstep_eq, iterateFiber_add]
    have h2steps : iterateFiber fiberStep 2 x = fiberStep (fiberStep x) := by
      rw [show (2 : Nat) = 1 + 1 from rfl, iterateFiber_add,
          iterateFiber_succ, iterateFiber_succ, iterateFiber_zero, iterateFiber_zero]
    rw [h2steps]
    exact ih (fiberStep (fiberStep x)) hodd' hfuel'

#print axioms val2_two_mul
#print axioms val2_three_mul
#print axioms streakFuel_burns_on_three_mod4
#print axioms streakFuel_burns_to_one_mod4

end ZeroRegimentLift