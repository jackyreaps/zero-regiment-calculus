/-
  collatz/ZeroRegimentEnforcedBridge.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Cross-Verification Bridge between:
    • ZeroRegimentFoundation (upstream non-Peano closure)
    • ZeroRegimentCombined (Syracuse valuation tower)
    • ZeroRegimentEnforced1D (Paper 17 downstream 1D Nat-kernel bridge)
  Axiom Audit Target: [propext, Classical.choice, Quot.sound]
  Author: James Dean (JackyReaps)
-/

import ZeroRegimentFoundation
import ZeroRegimentCombined
import ZeroRegimentEnforced1D

namespace ZeroRegimentEnforcedBridge

open ZeroRegimentFoundation
open ZeroRegimentHypercube
open ZeroRegimentCombined
open ZeroRegimentEnforced1D
open CollatzTransducer

theorem downstream_bridge_grounded :
    reflect (reflect canonicalBridgeSeed) = canonicalBridgeSeed :=
  canonicalBridgeSeed_closed

/-- Helper: `0 < b → b ≤ c → a / c ≤ a / b` (`Init`-only replacement for `Nat.div_le_div_left`). -/
private theorem div_le_div_of_le_left (a : Nat) {b c : Nat} (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  rw [Nat.le_div_iff_mul_le hb]
  calc
    (a / c) * b ≤ (a / c) * c := Nat.mul_le_mul_left (a / c) hbc
    _ ≤ a := Nat.div_mul_le_self a c

/-- Helper: `1 ≤ 2^j` for any `j : Nat`. -/
private theorem one_le_two_pow (j : Nat) : 1 ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    calc 1 ≤ 2 ^ k := ih
      _ = 2 ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_left (2 ^ k) (by decide)

/-- Helper: `2 ≤ val2 m → 4 ≤ 2 ^ val2 m`. -/
private theorem two_pow_val2_ge_four (m : Nat) (hv : 2 ≤ val2 m) : 4 ≤ 2 ^ val2 m := by
  obtain ⟨j, hj⟩ : ∃ j, val2 m = 2 + j := ⟨val2 m - 2, by omega⟩
  rw [hj, Nat.pow_add]
  have h1 : 1 ≤ 2 ^ j := one_le_two_pow j
  calc (4 : Nat) = 2 ^ 2 := rfl
    _ = 2 ^ 2 * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ 2 * 2 ^ j := Nat.mul_le_mul_left (2 ^ 2) h1

/-- `2 ≤ val2 (3 * n + 1) → (3 * n + 1) % 4 = 0` (manual witness; avoids `Nat.pow_dvd_pow`). -/
theorem mod4_eq_zero_of_val2_ge_two (n : Nat) (hv : 2 ≤ val2 (3 * n + 1)) :
    (3 * n + 1) % 4 = 0 := by
  have hpow : 2 ^ val2 (3 * n + 1) ∣ 3 * n + 1 :=
    pow_val2_dvd (3 * n + 1) (by omega)
  have h24 : 2 ^ 2 ∣ 2 ^ val2 (3 * n + 1) := by
    obtain ⟨j, hj⟩ : ∃ j, val2 (3 * n + 1) = 2 + j :=
      ⟨val2 (3 * n + 1) - 2, by omega⟩
    rw [hj, Nat.pow_add]
    exact ⟨2 ^ j, rfl⟩
  have h44 : 4 ∣ 3 * n + 1 := Nat.dvd_trans h24 hpow
  obtain ⟨q, hq⟩ := h44
  rw [hq]
  exact Nat.mul_mod_right 4 q

/-- `3 ≤ n → 2 ≤ val2 (3 * n + 1) → syracuse n < n`. -/
theorem syracuse_strict_drop_of_val2_ge_two
    (n : Nat) (hn : 3 ≤ n) (hv : 2 ≤ val2 (3 * n + 1)) :
    syracuse n < n := by
  have h4le : 4 ≤ 2 ^ val2 (3 * n + 1) := two_pow_val2_ge_four (3 * n + 1) hv
  have hsyr_le : syracuse n ≤ (3 * n + 1) / 4 := by
    show (3 * n + 1) / 2 ^ val2 (3 * n + 1) ≤ (3 * n + 1) / 4
    exact div_le_div_of_le_left (3 * n + 1) (by decide) h4le
  have hdiv_lt : (3 * n + 1) / 4 < n := by omega
  omega

theorem canonicalReduce_eq_div4_of_val2_ge_two
    (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (hv : 2 ≤ val2 (3 * n + 1)) :
    canonicalReduce n = (3 * n + 1) / 4 := by
  have hmod4 : (3 * n + 1) % 4 = 0 := mod4_eq_zero_of_val2_ge_two n hv
  have hn1 : ¬ (n ≤ 1) := by omega
  have h2 : ¬ (n % 2 = 0) := by omega
  unfold canonicalReduce
  rw [if_neg hn1, if_neg h2, if_pos hmod4]

theorem syracuse_canonical_shell_bridge
    (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (hv : 2 ≤ val2 (3 * n + 1)) :
    (3 * n + 1) % 4 = 0 ∧
    syracuse n ≤ canonicalReduce n ∧
    syracuse n < n ∧
    canonicalReduce n < n := by
  have hmod4 : (3 * n + 1) % 4 = 0 := mod4_eq_zero_of_val2_ge_two n hv
  have hcanon_eq : canonicalReduce n = (3 * n + 1) / 4 :=
    canonicalReduce_eq_div4_of_val2_ge_two n hn hodd hv
  have hprop : 1 ≤ (3 * n + 1) / 4 ∧ (3 * n + 1) / 4 < n :=
    prop_shell_contraction_div4 n hn hmod4
  have h4le : 4 ≤ 2 ^ val2 (3 * n + 1) := two_pow_val2_ge_four (3 * n + 1) hv
  have hsyr_le_div4 : syracuse n ≤ (3 * n + 1) / 4 := by
    show (3 * n + 1) / 2 ^ val2 (3 * n + 1) ≤ (3 * n + 1) / 4
    exact div_le_div_of_le_left (3 * n + 1) (by decide) h4le
  have hsyr_lt : syracuse n < n :=
    syracuse_strict_drop_of_val2_ge_two n hn hv
  refine ⟨hmod4, ?_, hsyr_lt, ?_⟩
  · rw [hcanon_eq]; exact hsyr_le_div4
  · rw [hcanon_eq]; exact hprop.2

theorem syracuse_eq_classicalUnprojected_of_mod4_three
    (n : Nat) (hmod : n % 4 = 3) :
    syracuse n = classicalUnprojected n ∧ n < syracuse n := by
  have hv1 : val2 (3 * n + 1) = 1 := by
    have h1 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    have hodd_half : ((3 * n + 1) / 2) % 2 = 1 := by omega
    rw [h1, val2_two_mul _ (by omega), val2_of_odd _ hodd_half]
  have hsyr_eq : syracuse n = (3 * n + 1) / 2 := by
    show (3 * n + 1) / 2 ^ val2 (3 * n + 1) = (3 * n + 1) / 2
    rw [hv1, Nat.pow_one]
  have hclass_eq : classicalUnprojected n = (3 * n + 1) / 2 := by
    have hn1 : ¬ (n ≤ 1) := by omega
    have h2 : ¬ (n % 2 = 0) := by omega
    have h3 : ¬ ((3 * n + 1) % 4 = 0) := by omega
    unfold classicalUnprojected
    rw [if_neg hn1, if_neg h2, if_neg h3]
  refine ⟨?_, ?_⟩
  · rw [hsyr_eq, hclass_eq]
  · rw [hsyr_eq]
    omega

#print axioms downstream_bridge_grounded
#print axioms syracuse_canonical_shell_bridge
#print axioms syracuse_eq_classicalUnprojected_of_mod4_three

end ZeroRegimentEnforcedBridge
