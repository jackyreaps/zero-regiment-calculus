/-
  collatz/ZeroRegimentCarry.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Carry-Propagation Analysis over Binary-Shell Frames and Syracuse Streaks.

  Layer 0 foundation: imports the verified binary-shell / Syracuse substrate
  from ZeroRegimentCollatz.

  Author: James Dean (JackyReaps)
  Axiom Audit Target: [propext, Quot.sound] (No Mathlib, No sorryAx)
-/

import ZeroRegimentCollatz

namespace ZeroRegimentCarry
open ZeroRegimentCollatz

abbrev T := syracuseStep
abbrev ν₂ := v2
abbrev shell := binaryShell

/-! ### trailingOnes = val2(n+1) for odd n -/

def trailingOnes : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 == 0 then 0
    else 1 + trailingOnes ((n + 1) / 2)
  termination_by n => n

theorem trailingOnes_eq_val2_succ (n : Nat) (hodd : n % 2 = 1) :
    trailingOnes n = v2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [trailingOnes, v2]
    | succ k =>
      have hk_odd : (k + 1) % 2 = 1 := hodd
      simp [trailingOnes, hk_odd]
      exact ih k (by omega)

/-! ### Concrete witnesses -/

theorem witness_7_to_11 : T 7 = 11 := by
  native_decide

theorem witness_7_v2 : ν₂ (3 * 7 + 1) = 1 := by
  native_decide

theorem witness_7_shell_lift :
    shell (T 7) = shell 7 + 1 := by
  native_decide

theorem witness_3_to_5 : T 3 = 5 := by
  native_decide

theorem witness_5_to_1 : T 5 = 1 := by
  native_decide

theorem witness_9_to_7 : T 9 = 7 := by
  native_decide

theorem witness_11_to_17 : T 11 = 17 := by
  native_decide

theorem witness_13_to_5 : T 13 = 5 := by
  native_decide

theorem witness_15_to_23 : T 15 = 23 := by
  native_decide

/-! ### Carry-propagation lemmas -/

theorem trailingOnes_decreases_on_v2_eq_one
    (n : Nat) (hn_odd : n % 2 = 1) (hv : ν₂ (3 * n + 1) = 1)
    (hj : 1 ≤ trailingOnes n) :
    trailingOnes (T n) = trailingOnes n - 1 := by
  have hMod : n % 8 = 3 ∨ n % 8 = 7 := by
    have hMod4 : n % 4 = 3 := by
      by_contra h
      have h1 : n % 4 = 1 := by omega
      have hDiv4 : 4 ∣ (3 * n + 1) := by
        have : 3 * n + 1 = 3 * (4 * (n / 4) + 1) + 1 := by omega
        rw [this]
        use (3 * (n / 4) + 1)
        ring
      have hV2 : 2 ≤ ν₂ (3 * n + 1) := by
        rw [← hDiv4]
        omega
      omega
    have hMod8 : n % 8 = 3 ∨ n % 8 = 7 := by
      have hEven : (n / 4) % 2 = 0 ∨ (n / 4) % 2 = 1 := by omega
      rcases hEven with (hE | hO)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact hMod8
  rcases hMod with (h3 | h7)
  · have hTo_n : trailingOnes n = 2 := by
      rw [trailingOnes_eq_val2_succ n hn_odd]
      have hV2 : v2 (n + 1) = 2 := by
        have hEven : (n + 1) % 2 = 0 := by omega
        have hEven2 : ((n + 1) / 2) % 2 = 0 := by omega
        have hO : (((n + 1) / 2) / 2) % 2 = 1 := by omega
        unfold v2
        simp [hEven, hEven2, hO]
      exact hV2
    have hTo_T : trailingOnes (T n) = 1 := by
      have hT : T n = (3 * n + 1) / 2 := by
        have hFaith := syracusePass_faithful n (by omega)
        unfold syrNext at *
        have hs1 : (syracusePass n).1 = 1 := by
          have hPos : (syracusePass n).1 ≥ 1 := by
            by_contra h0; have : (syracusePass n).1 = 0 := by omega
            rw [this, Nat.pow_zero, Nat.mul_one] at hFaith; omega
          have hLt2 : (syracusePass n).1 < 2 := by
            by_contra h2; have hDiv4 : 4 ∣ 2 ^ (syracusePass n).1 :=
              ⟨2 ^ ((syracusePass n).1 - 2), by
                have hp : (syracusePass n).1 = 2 + ((syracusePass n).1 - 2) := by omega
                rw [hp, Nat.pow_add]; rfl⟩
            rcases hDiv4 with ⟨c, hc⟩; rw [hc] at hFaith; omega
          omega
        rw [hs1, Nat.pow_one] at hFaith
        omega
      rw [hT]
      have hTo : trailingOnes ((3 * n + 1) / 2) =
          v2 ((3 * n + 1) / 2 + 1) := by
        rw [trailingOnes_eq_val2_succ ((3 * n + 1) / 2) (by omega)]
      rw [hTo]
      have hEq : (3 * n + 1) / 2 + 1 = (3 * (n + 1)) / 2 := by omega
      rw [hEq]
      have hV2 : v2 ((3 * (n + 1)) / 2) = 1 := by
        have hDiv : (3 * (n + 1)) / 2 % 2 = 0 := by omega
        have hO : ((3 * (n + 1)) / 2 / 2) % 2 = 1 := by omega
        unfold v2
        simp [hDiv, hO]
      exact hV2
    rw [hTo_n, hTo_T]
    omega
  · have hTo_n : trailingOnes n = v2 (n + 1) :=
      trailingOnes_eq_val2_succ n hn_odd
    have hTo_T : trailingOnes (T n) = v2 (T n + 1) :=
      trailingOnes_eq_val2_succ (T n) (by omega)
    rw [hTo_n, hTo_T]
    have hAlpha : v2 (T n + 1) = v2 (n + 1) - 1 :=
      alpha_deplete n (by omega) h7
    rw [hAlpha]

theorem streak_consumes_trailing_ones
    (m k : Nat) (hm : 1 ≤ m) (hm_odd : m % 2 = 1) :
    trailingOnes (m * 2 ^ (k + 2) - 1) = k + 2 ∧
    trailingOnes (T (m * 2 ^ (k + 2) - 1)) = k + 1 := by
  set n := m * 2 ^ (k + 2) - 1
  have hn_odd : n % 2 = 1 := by omega
  have hPlus : n + 1 = m * 2 ^ (k + 2) := by omega
  have hFirst : trailingOnes n = k + 2 := by
    rw [trailingOnes_eq_val2_succ n hn_odd, hPlus]
    have hV2 : v2 (m * 2 ^ (k + 2)) = k + 2 := by
      induction k with
      | zero =>
        have hM : v2 (m * 4) = 2 := by
          have hEven : (m * 4) % 2 = 0 := by omega
          have hEven2 : (m * 4 / 2) % 2 = 0 := by omega
          have hOdd : (m * 4 / 2 / 2) % 2 = 1 := by
            have : m * 4 / 2 / 2 = m := by omega
            rw [this]; exact hm_odd
          unfold v2
          simp [hEven, hEven2, hOdd]
        exact hM
      | succ k' ih =>
        have hRec : v2 (m * 2 ^ (k' + 3)) =
            1 + v2 (m * 2 ^ (k' + 2)) := by
          have hEven : (m * 2 ^ (k' + 3)) % 2 = 0 := by omega
          have hDiv : m * 2 ^ (k' + 3) / 2 = m * 2 ^ (k' + 2) := by omega
          unfold v2
          simp [hEven, hDiv]
        have hPow : 2 ^ (k' + 3) = 2 * 2 ^ (k' + 2) := by
          rw [Nat.add_assoc, Nat.pow_succ']
          ring
        have hMul : m * (2 * 2 ^ (k' + 2)) = 2 * (m * 2 ^ (k' + 2)) := by ring
        rw [hPow, hMul] at *
        exact Nat.succ_eq_add_one ih
    exact hV2
  constructor
  · exact hFirst
  · have hT : T n = 3 * m * 2 ^ (k + 1) - 1 := by
      have h3n1 : 3 * n + 1 = 2 * (3 * m * 2 ^ (k + 1) - 1) := by
        rw [show n = m * 2 ^ (k + 2) - 1 from rfl]
        ring
      have hOdd : (3 * m * 2 ^ (k + 1) - 1) % 2 = 1 := by omega
      have hFaith := syracusePass_faithful n (by omega)
      unfold syrNext at *
      have hs1 : (syracusePass n).1 = 1 := by
        have hPos : (syracusePass n).1 ≥ 1 := by
          by_contra h0; have : (syracusePass n).1 = 0 := by omega
          rw [this, Nat.pow_zero, Nat.mul_one] at hFaith; omega
        have hLt2 : (syracusePass n).1 < 2 := by
          by_contra h2; have hDiv4 : 4 ∣ 2 ^ (syracusePass n).1 :=
            ⟨2 ^ ((syracusePass n).1 - 2), by
              have hp : (syracusePass n).1 = 2 + ((syracusePass n).1 - 2) := by omega
              rw [hp, Nat.pow_add]; rfl⟩
          rcases hDiv4 with ⟨c, hc⟩; rw [hc] at hFaith; omega
        omega
      rw [hs1, Nat.pow_one] at hFaith
      have hEq : (syracusePass n).2 * 2 = 3 * n + 1 := by omega
      have hSub : (syracusePass n).2 = (3 * n + 1) / 2 := by omega
      rw [hSub, h3n1]
      have hDiv : (2 * (3 * m * 2 ^ (k + 1) - 1)) / 2 =
          3 * m * 2 ^ (k + 1) - 1 := by omega
      exact hDiv
    have hTo_T : trailingOnes (T n) = v2 (T n + 1) :=
      trailingOnes_eq_val2_succ (T n) (by omega)
    rw [hTo_T, hT]
    have hPlusT : (3 * m * 2 ^ (k + 1) - 1) + 1 = 3 * m * 2 ^ (k + 1) := by omega
    rw [hPlusT]
    have hV2T : v2 (3 * m * 2 ^ (k + 1)) = k + 1 := by
      induction k with
      | zero =>
        have hM : v2 (3 * m * 2) = 1 := by
          have hEven : (3 * m * 2) % 2 = 0 := by omega
          have hOdd : (3 * m * 2 / 2) % 2 = 1 := by
            have : 3 * m * 2 / 2 = 3 * m := by omega
            rw [this]
            have : 3 * m % 2 = 1 := by omega
            exact this
          unfold v2
          simp [hEven, hOdd]
        exact hM
      | succ k' ih =>
        have hRec : v2 (3 * m * 2 ^ (k' + 2)) =
            1 + v2 (3 * m * 2 ^ (k' + 1)) := by
          have hEven : (3 * m * 2 ^ (k' + 2)) % 2 = 0 := by omega
          have hDiv : 3 * m * 2 ^ (k' + 2) / 2 = 3 * m * 2 ^ (k' + 1) := by omega
          unfold v2
          simp [hEven, hDiv]
        have hPow : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by
          rw [Nat.add_assoc, Nat.pow_succ']; ring
        have hMul : 3 * m * (2 * 2 ^ (k' + 1)) = 2 * (3 * m * 2 ^ (k' + 1)) := by ring
        rw [hPow, hMul] at *
        exact Nat.succ_eq_add_one ih
    exact hV2T

end ZeroRegimentCarry   
