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

/-- Inter-cycle upper-bit decomposition (Paper 06, Theorem 1.3):
    if `x₀ = μ * 2 ^ (a + r) + ρ` and `2 ^ (a + r - 1) * x₁ = 3 ^ r * x₀ + C`,
    then `x₁` decomposes cleanly into `2 * 3 ^ r * μ + κ` where `2 ^ (a + r - 1) * κ = 3 ^ r * ρ + C`. -/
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
  have hmul_eq : 2 ^ (a + r - 1) * x₁ = 2 ^ (a + r - 1) * (2 * 3 ^ r * μ + κ) := by
    rw [hexp, hx₀, hpow, Nat.mul_add, ← hκ]
    have hterm : 3 ^ r * (μ * (2 ^ (a + r - 1) * 2)) = 2 ^ (a + r - 1) * (2 * 3 ^ r * μ) := by
      rw [← Nat.mul_assoc (3 ^ r) μ, Nat.mul_comm (3 ^ r * μ), Nat.mul_assoc (2 ^ (a + r - 1)) 2,
          ← Nat.mul_assoc 2 (3 ^ r) μ]
    rw [hterm, Nat.mul_add, Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left hpos hmul_eq

/-- Helper: `M ≤ halvingSum x M` whenever `1 ≤ v₂(3 * syracuseOrbit x j + 1)` for all `j < M`. -/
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

/-- Universal affine offset upper bound (Paper 06, Theorem 3.2):
    `affineOffset x M + 2 ^ halvingSum x M ≤ 2 ^ (halvingSum x M - M) * 3 ^ M`. -/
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
    have hmul : 2 ^ a0 * (affineOffset (syracuseStep x) M + 2 ^ AM) ≤
        2 ^ a0 * (2 ^ (AM - M) * 3 ^ M) :=
      Nat.mul_le_mul_left (2 ^ a0) ih
    rw [Nat.mul_add, ← Nat.pow_add] at hmul
    have hexp_eq : a0 + (AM - M) = (a0 + AM - (M + 1)) + 1 := by omega
    have hpow_rhs : 2 ^ a0 * (2 ^ (AM - M) * 3 ^ M) =
        2 * (2 ^ (a0 + AM - (M + 1)) * 3 ^ M) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, hexp_eq, Nat.pow_succ,
          Nat.mul_comm (2 ^ (a0 + AM - (M + 1))) 2, Nat.mul_assoc]
    have h3M_le : 3 ^ M ≤ 2 ^ (a0 + AM - (M + 1)) * 3 ^ M := by
      have hp : 1 ≤ 2 ^ (a0 + AM - (M + 1)) := two_pow_pos _
      have : 1 * 3 ^ M ≤ 2 ^ (a0 + AM - (M + 1)) * 3 ^ M :=
        Nat.mul_le_mul_right (3 ^ M) hp
      omega
    have h3_succ : 2 ^ (a0 + AM - (M + 1)) * 3 ^ (M + 1) =
        3 * (2 ^ (a0 + AM - (M + 1)) * 3 ^ M) := by
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ M) 3, ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ (a0 + AM - (M + 1))) 3, Nat.mul_assoc]
    omega

/- Axiom audit -/
#print axioms inter_cycle_affine_decomposition
#print axioms halvingSum_ge_steps
#print axioms affineOffset_upper_bound

end ZeroRegimentBitLock
