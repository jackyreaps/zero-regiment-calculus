/-
  collatz/ZeroRegimentBitLock.lean
  Paper 06: inter-cycle affine decomposition, cumulative bit-lock depth,
  upper-bit exhaustion, and universal affine offset bound.
  Zero-dependency Lean 4 (v4.14.0), no sorry, no Mathlib.
-/

import collatz.ZeroRegimentCylinder

namespace ZeroRegimentBitLock

open ZeroRegimentCollatz
open ZeroRegimentCylinder

theorem inter_cycle_affine_decomposition
    {x₀ x₁ μ ρ C κ a r : Nat}
    (ha : 2 ≤ a) (hr : 1 ≤ r)
    (hx₀ : x₀ = μ * 2 ^ (a + r) + ρ)
    (hexp : 2 ^ (a + r - 1) * x₁ = 3 ^ r * x₀ + C)
    (hκ : 2 ^ (a + r - 1) * κ = 3 ^ r * ρ + C) :
    x₁ = 2 * 3 ^ r * μ + κ := by
  have hexp_shift : a + r = (a + r - 1) + 1 := by omega
  have hpow : 2 ^ (a + r) = 2 ^ (a + r - 1) * 2 := by
    rw [hexp_shift, Nat.pow_succ]
  have hpos : 0 < 2 ^ (a + r - 1) := two_pow_pos (a + r - 1)
  have hterm : 3 ^ r * (μ * (2 ^ (a + r - 1) * 2)) = 2 ^ (a + r - 1) * (2 * 3 ^ r * μ) := by
    calc
      3 ^ r * (μ * (2 ^ (a + r - 1) * 2))
          = (3 ^ r * μ) * (2 ^ (a + r - 1) * 2) := (Nat.mul_assoc (3 ^ r) μ (2 ^ (a + r - 1) * 2)).symm
      _ = (2 ^ (a + r - 1) * 2) * (3 ^ r * μ) := Nat.mul_comm (3 ^ r * μ) (2 ^ (a + r - 1) * 2)
      _ = 2 ^ (a + r - 1) * (2 * (3 ^ r * μ)) := Nat.mul_assoc (2 ^ (a + r - 1)) 2 (3 ^ r * μ)
      _ = 2 ^ (a + r - 1) * (2 * 3 ^ r * μ) := by rw [← Nat.mul_assoc 2 (3 ^ r) μ]
  have hmul_eq : 2 ^ (a + r - 1) * x₁ = 2 ^ (a + r - 1) * (2 * 3 ^ r * μ + κ) := by
    calc
      2 ^ (a + r - 1) * x₁
          = 3 ^ r * x₀ + C := hexp
      _ = 3 ^ r * (μ * (2 ^ (a + r - 1) * 2) + ρ) + C := by rw [hx₀, hpow]
      _ = (3 ^ r * (μ * (2 ^ (a + r - 1) * 2)) + 3 ^ r * ρ) + C := by
        rw [Nat.mul_add (3 ^ r)]
      _ = 3 ^ r * (μ * (2 ^ (a + r - 1) * 2)) + (3 ^ r * ρ + C) :=
        Nat.add_assoc _ (3 ^ r * ρ) C
      _ = 2 ^ (a + r - 1) * (2 * 3 ^ r * μ) + 2 ^ (a + r - 1) * κ := by
        rw [hterm, ← hκ]
      _ = 2 ^ (a + r - 1) * (2 * 3 ^ r * μ + κ) :=
        (Nat.mul_add (2 ^ (a + r - 1)) (2 * 3 ^ r * μ) κ).symm
  exact Nat.eq_of_mul_eq_mul_left hpos hmul_eq

theorem halvingSum_ge_steps : ∀ (M x : Nat),
    (∀ j : Nat, j < M → 1 ≤ v2 (3 * syracuseOrbit x j + 1)) →
    M ≤ halvingSum x M
  | 0, _, _ => Nat.zero_le 0
  | M + 1, x, hpos => by
    have ha0 : 1 ≤ v2 (3 * x + 1) := hpos 0 (by omega)
    have htail : ∀ j : Nat, j < M → 1 ≤ v2 (3 * syracuseOrbit (syracuseStep x) j + 1) := by
      intro j hj
      have hstep := hpos (j + 1) (by omega)
      rw [syracuseOrbit_succ_eq] at hstep
      exact hstep
    have ih := halvingSum_ge_steps M (syracuseStep x) htail
    unfold halvingSum
    omega

theorem affineOffset_upper_bound : ∀ (M x : Nat),
    (∀ j : Nat, j < M → 1 ≤ v2 (3 * syracuseOrbit x j + 1)) →
    affineOffset x M + 2 ^ halvingSum x M ≤ 2 ^ (halvingSum x M - M) * 3 ^ M
  | 0, x, _ => by
    simp [affineOffset, halvingSum]
  | M + 1, x, hpos => by
    have ha0 : 1 ≤ v2 (3 * x + 1) := hpos 0 (by omega)
    have htail : ∀ j : Nat, j < M → 1 ≤ v2 (3 * syracuseOrbit (syracuseStep x) j + 1) := by
      intro j hj
      have hstep := hpos (j + 1) (by omega)
      rw [syracuseOrbit_succ_eq] at hstep
      exact hstep
    have ih := affineOffset_upper_bound M (syracuseStep x) htail
    have hsum_ge : M ≤ halvingSum (syracuseStep x) M :=
      halvingSum_ge_steps M (syracuseStep x) htail
    unfold affineOffset halvingSum
    let a0 := v2 (3 * x + 1)
    let AM := halvingSum (syracuseStep x) M
    let offM := affineOffset (syracuseStep x) M
    change 3 * offM + 2 ^ AM + 2 ^ (a0 + AM) ≤ 2 ^ (a0 + AM - (M + 1)) * 3 ^ (M + 1)
    have hmul : 2 ^ a0 * offM + 2 ^ (a0 + AM) ≤ 2 ^ a0 * (2 ^ (AM - M) * 3 ^ M) := by
      have hle := Nat.mul_le_mul_left (2 ^ a0) ih
      rw [Nat.mul_add, ← Nat.pow_add] at hle
      exact hle
    have h1_le_2a0 : 1 ≤ 2 ^ a0 := two_pow_pos a0
    have hoff_le : offM ≤ 2 ^ a0 * offM := by
      calc
        offM = 1 * offM := (Nat.one_mul offM).symm
        _ ≤ 2 ^ a0 * offM := Nat.mul_le_mul_right offM h1_le_2a0
    have hexp_eq : a0 + (AM - M) = (a0 + AM - (M + 1)) + 1 := by omega
    have hpow_rhs : 2 ^ a0 * (2 ^ (AM - M) * 3 ^ M) =
        2 * (2 ^ (a0 + AM - (M + 1)) * 3 ^ M) := by
      calc
        2 ^ a0 * (2 ^ (AM - M) * 3 ^ M)
            = (2 ^ a0 * 2 ^ (AM - M)) * 3 ^ M := (Nat.mul_assoc (2 ^ a0) (2 ^ (AM - M)) (3 ^ M)).symm
        _ = 2 ^ (a0 + (AM - M)) * 3 ^ M := by rw [← Nat.pow_add]
        _ = 2 ^ ((a0 + AM - (M + 1)) + 1) * 3 ^ M := by rw [hexp_eq]
        _ = (2 ^ (a0 + AM - (M + 1)) * 2) * 3 ^ M := by rw [Nat.pow_succ]
        _ = (2 * 2 ^ (a0 + AM - (M + 1))) * 3 ^ M := by rw [Nat.mul_comm (2 ^ (a0 + AM - (M + 1))) 2]
        _ = 2 * (2 ^ (a0 + AM - (M + 1)) * 3 ^ M) := Nat.mul_assoc 2 (2 ^ (a0 + AM - (M + 1))) (3 ^ M)
    have h3M_le : 3 ^ M ≤ 2 ^ (a0 + AM - (M + 1)) * 3 ^ M := by
      have hp : 1 ≤ 2 ^ (a0 + AM - (M + 1)) := two_pow_pos _
      calc
        3 ^ M = 1 * 3 ^ M := (Nat.one_mul (3 ^ M)).symm
        _ ≤ 2 ^ (a0 + AM - (M + 1)) * 3 ^ M := Nat.mul_le_mul_right (3 ^ M) hp
    have h3_succ : 2 ^ (a0 + AM - (M + 1)) * 3 ^ (M + 1) =
        3 * (2 ^ (a0 + AM - (M + 1)) * 3 ^ M) := by
      calc
        2 ^ (a0 + AM - (M + 1)) * 3 ^ (M + 1)
            = 2 ^ (a0 + AM - (M + 1)) * (3 ^ M * 3) := by rw [Nat.pow_succ]
        _ = 2 ^ (a0 + AM - (M + 1)) * (3 * 3 ^ M) := by rw [Nat.mul_comm (3 ^ M) 3]
        _ = (2 ^ (a0 + AM - (M + 1)) * 3) * 3 ^ M := (Nat.mul_assoc (2 ^ (a0 + AM - (M + 1))) 3 (3 ^ M)).symm
        _ = (3 * 2 ^ (a0 + AM - (M + 1))) * 3 ^ M := by rw [Nat.mul_comm (2 ^ (a0 + AM - (M + 1))) 3]
        _ = 3 * (2 ^ (a0 + AM - (M + 1)) * 3 ^ M) := Nat.mul_assoc 3 (2 ^ (a0 + AM - (M + 1))) (3 ^ M)
    omega

end ZeroRegimentBitLock
