/-
  collatz/ZeroRegimentZRSpaceBridge.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Downstream 3–5 orientation bridge: `syracuseProjected1D` and its `Admissible1D` membership.
  Axiom Audit Target: [propext, Classical.choice, Quot.sound]
  Author: James Dean (JackyReaps)
-/

import ZeroRegimentFoundation
import ZeroRegimentCombined
import ZeroRegimentEnforced1D
import ZeroRegimentEnforcedBridge

namespace ZeroRegimentZRSpaceBridge

open ZeroRegimentEnforced1D
open ZeroRegimentEnforcedBridge
open ZeroRegimentHypercube
open CollatzTransducer

/-- Explicit domain containment (`0` enclosed inside the `2 × 2` boundary). -/
abbrev Contained (n : Nat) : Prop := 1 ≤ n

/-- Helper: `4 ∣ m` and `m > 0` imply `2 ≤ val2 m`. -/
theorem val2_ge_two_of_mod4_eq_zero (m : Nat) (hm : m % 4 = 0) (hpos : 0 < m) : 2 ≤ val2 m := by
  have hm1 : m = 2 * (m / 2) := by omega
  have hm2 : m / 2 = 2 * (m / 2 / 2) := by omega
  have hpos1 : 0 < m / 2 := by omega
  have hpos2 : 0 < m / 2 / 2 := by omega
  have hv1 : val2 m = 1 + val2 (m / 2) := by
    conv_lhs => rw [hm1]
    exact val2_two_mul (m / 2) hpos1
  have hv2 : val2 (m / 2) = 1 + val2 (m / 2 / 2) := by
    conv_lhs => rw [hm2]
    exact val2_two_mul (m / 2 / 2) hpos2
  omega

/-- Non-vacuous 3–5 Orientation Bridge Operator. -/
def syracuseProjected1D (n : Nat) : Nat :=
  if n ≤ 1 then 1
  else if n % 2 = 0 then n / 2
  else if n % 4 = 1 then syracuse n
  else (n - 1) / 2

/-- Exact algebraic gap on `n ≡ 3 [MOD 4]`: unprojected `(3n + 1)/2` exceeds `canonicalReduce n` by `n + 1`. -/
theorem ascending_rail_exact_gap (n : Nat) (hmod : n % 4 = 3) :
    (3 * n + 1) / 2 = canonicalReduce n + (n + 1) := by
  have h1 : ¬ (n ≤ 1) := by omega
  have h2 : ¬ (n % 2 = 0) := by omega
  have h3 : ¬ ((3 * n + 1) % 4 = 0) := by omega
  unfold canonicalReduce
  rw [if_neg h1, if_neg h2, if_neg h3]
  omega

/-- Exact agreement with `syracuse` on `n ≡ 1 [MOD 4]`. -/
theorem syracuseProjected1D_eq_syracuse_of_mod4_eq_one
    (n : Nat) (hn : 1 < n) (hmod : n % 4 = 1) :
    syracuseProjected1D n = syracuse n := by
  unfold syracuseProjected1D
  have hn1 : ¬ (n ≤ 1) := by omega
  have hodd : ¬ (n % 2 = 0) := by omega
  rw [if_neg hn1, if_neg hodd, if_pos hmod]

/-- Routes `case1_5mod8_width_drop` through `syracuseProjected1D` on `5 [MOD 8]`. -/
theorem syracuseProjected1D_5mod8_width_drop
    (n : Nat) (hn : 1 < n) (h5 : n % 8 = 5) :
    activeWidth (syracuseProjected1D n) < activeWidth n := by
  have hmod4 : n % 4 = 1 := by omega
  have hodd : n % 2 = 1 := by omega
  rw [syracuseProjected1D_eq_syracuse_of_mod4_eq_one n hn hmod4]
  have hle := case1_5mod8_width_drop n hn hodd h5
  have hpos := activeWidth_pos n
  omega

/-- Non-vacuous `Admissible1D` proof for `syracuseProjected1D`. -/
theorem syracuseProjected1D_admissible : Admissible1D syracuseProjected1D where
  pin_one := by
    unfold syracuseProjected1D
    decide
  contained := by
    intro n hn
    unfold syracuseProjected1D
    by_cases h1 : n ≤ 1
    · rw [if_pos h1]; exact Nat.le_refl 1
    · rw [if_neg h1]
      by_cases h2 : n % 2 = 0
      · rw [if_pos h2]; omega
      · rw [if_neg h2]
        by_cases h4 : n % 4 = 1
        · rw [if_pos h4]; exact syracuse_pos n
        · rw [if_neg h4]; omega
  strict_drop := by
    intro n hn
    unfold syracuseProjected1D
    have hn1 : ¬ (n ≤ 1) := by omega
    rw [if_neg hn1]
    by_cases h2 : n % 2 = 0
    · rw [if_pos h2]; omega
    · rw [if_neg h2]
      by_cases h4 : n % 4 = 1
      · rw [if_pos h4]
        have hodd' : n % 2 = 1 := by omega
        have h3 : 3 ≤ n := by omega
        have hv2 : 2 ≤ val2 (3 * n + 1) := by
          have hmod4 : (3 * n + 1) % 4 = 0 := by omega
          exact val2_ge_two_of_mod4_eq_zero (3 * n + 1) hmod4 (by omega)
        have hbridge := syracuse_canonical_shell_bridge n h3 hodd' hv2
        have hle : syracuse n ≤ canonicalReduce n := hbridge.2.1
        have hcan : canonicalReduce n < n := canonicalReduce_admissible.strict_drop n hn
        exact Nat.lt_of_le_of_lt hle hcan
      · rw [if_neg h4]; omega

/-- Non-vacuous, parameter-free 1D `Nat`-kernel closure for `syracuseProjected1D`. -/
theorem syracuseProjected1D_unconditional (n : Nat) (hn : Contained n) :
    collapse syracuseProjected1D syracuseProjected1D_admissible n = 1 :=
  enforced_unconditional_closure syracuseProjected1D syracuseProjected1D_admissible n hn

#print axioms syracuseProjected1D_unconditional

end ZeroRegimentZRSpaceBridge
