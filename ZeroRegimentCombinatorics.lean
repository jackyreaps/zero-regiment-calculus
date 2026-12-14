import ZeroRegimentCalculus

/-!
# ZeroRegimentCombinatorics: Geometric Shell Sums, Cumulative Capacity Laws, and Power Observables

Intentionally `sorry`-free, pure Lean 4 core (`leanprover/lean4:v4.14.0`).
Imports `ZeroRegimentCalculus` (base module, DOI: `10.5281/zenodo.25203436`).
Formalizes §1–§3 of `docs/04_COMBINATORICS_HARMONICS.md`.
-/

open ZeroRegimentCalculus

namespace ZeroRegimentCalculus

/-! ### Cumulative Ceiling & Differential Sums -/

/-- Cumulative ceiling sum `Σ_{k=0}^{n-1} S_k`. -/
def cumulativeCeiling (reg : ZeroRegiment) : Nat → Nat
  | 0 => 0
  | n + 1 => cumulativeCeiling reg n + reg.shellCeiling n

/-- Cumulative differential capacity `Σ_{k=0}^{n-1} ΔS_k`. -/
def cumulativeDifferential (reg : ZeroRegiment) : Nat → Nat
  | 0 => 0
  | n + 1 => cumulativeDifferential reg n + reg.shellDifferential n

/-- Helper monotonicity from shell `0` to shell `k`. -/
private theorem shellCeiling_zero_le (reg : ZeroRegiment) (k : Nat) :
    reg.shellCeiling 0 ≤ reg.shellCeiling k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ j ihj =>
    have hStep := (zero_regiment_derives_monotone_refinement reg j).2.1
    exact Nat.le_trans ihj (Nat.le_of_lt hStep)

/-- **Theorem 1.1 (Geometric Series on Zero-Free Shells):**
    `(b − 1) · Σ_{k<n} S_k = S_n − S_0`. -/
theorem cumulative_ceiling_closed_form (reg : ZeroRegiment) (n : Nat) :
    (reg.scaleFactor - 1) * cumulativeCeiling reg n =
      reg.shellCeiling n - reg.shellCeiling 0 := by
  induction n with
  | zero =>
    unfold cumulativeCeiling
    simp [ZeroRegiment.shellCeiling]
  | succ k ih =>
    unfold cumulativeCeiling
    rw [Nat.mul_add, ih]
    have hDiff := (zero_regiment_derives_monotone_refinement reg k).2.2.1
    have hSub : (reg.scaleFactor - 1) * reg.shellCeiling k
              = reg.shellCeiling (k + 1) - reg.shellCeiling k := by
      rw [Nat.mul_comm, ← hDiff]
      rfl
    rw [hSub]
    have hLe : reg.shellCeiling k ≤ reg.shellCeiling (k + 1) :=
      Nat.le_of_lt (zero_regiment_derives_monotone_refinement reg k).2.1
    have hLe0 : reg.shellCeiling 0 ≤ reg.shellCeiling k :=
      shellCeiling_zero_le reg k
    omega

/-- **Theorem 2.1 (Cumulative Differential Span):**
    `Σ_{k<n} ΔS_k = S_n − S_0`. -/
theorem cumulative_differential_equals_ceiling_span (reg : ZeroRegiment) (n : Nat) :
    cumulativeDifferential reg n = reg.shellCeiling n - reg.shellCeiling 0 := by
  induction n with
  | zero => unfold cumulativeDifferential; simp
  | succ k ih =>
    unfold cumulativeDifferential
    rw [ih]
    unfold ZeroRegiment.shellDifferential
    have hLe : reg.shellCeiling k ≤ reg.shellCeiling (k + 1) :=
      Nat.le_of_lt (zero_regiment_derives_monotone_refinement reg k).2.1
    have hLe0 : reg.shellCeiling 0 ≤ reg.shellCeiling k :=
      shellCeiling_zero_le reg k
    omega

/-! ### Power-Observable Derivatives -/

/-- **Theorem 3.1 (Quadratic Shell Derivative):** `D_R(S_k²) = S_k · (b + 1)`. -/
theorem quadratic_ceiling_derivative_identity (reg : ZeroRegiment) (k : Nat) :
    reg.regimentDerivative
      (fun j => (reg.shellCeiling j : Int) * (reg.shellCeiling j : Int)) k
    = (reg.shellCeiling k : Int) * ((reg.scaleFactor : Int) + 1) := by
  unfold ZeroRegiment.regimentDerivative
  dsimp only
  have hNext : reg.shellCeiling (k + 1) = reg.shellCeiling k * reg.scaleFactor := by
    unfold ZeroRegiment.shellCeiling
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  have hDiff := (zero_regiment_derives_monotone_refinement reg k).2.2.1
  have hDiffNe : (reg.shellDifferential k : Int) ≠ 0 := by
    have := (zero_regiment_derives_monotone_refinement reg k).2.2.2
    omega
  let Sk : Int := (reg.shellCeiling k : Int)
  let bk : Int := (reg.scaleFactor : Int)
  have hNextI : (reg.shellCeiling (k + 1) : Int) = Sk * bk := by
    show (reg.shellCeiling (k + 1) : Int) = (reg.shellCeiling k : Int) * (reg.scaleFactor : Int)
    rw [hNext, Int.ofNat_mul]
  have hDiffI : (reg.shellDifferential k : Int) = Sk * (bk - 1) := by
    show (reg.shellDifferential k : Int) = (reg.shellCeiling k : Int) * ((reg.scaleFactor : Int) - 1)
    rw [hDiff]
    have hSub : ((reg.scaleFactor - 1 : Nat) : Int) = (reg.scaleFactor : Int) - 1 :=
      Int.ofNat_sub (by have := reg.factor_gt_one; omega : 1 ≤ reg.scaleFactor)
    rw [Int.ofNat_mul, hSub]
  have hKey : (Sk * bk) * (Sk * bk) - Sk * Sk =
      (Sk * (bk + 1)) * (Sk * (bk - 1)) := by
    have h1 : (Sk * bk) * (Sk * bk) = Sk * Sk * (bk * bk) := by ac_rfl
    have h2 : (Sk * (bk + 1)) * (Sk * (bk - 1)) = Sk * Sk * ((bk + 1) * (bk - 1)) := by
      ac_rfl
    have h3 : (bk + 1) * (bk - 1) = bk * bk - 1 := by
      rw [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    rw [h1, h2, h3, Int.mul_sub, Int.mul_one]
  change ((reg.shellCeiling (k + 1) : Int) * (reg.shellCeiling (k + 1) : Int) - Sk * Sk) /
      (reg.shellDifferential k : Int) = Sk * (bk + 1)
  rw [hNextI, hKey, hDiffI]
  rw [hDiffI] at hDiffNe
  exact Int.mul_ediv_cancel _ hDiffNe

/-! ### Core Axiom Audit -/
#print axioms cumulative_ceiling_closed_form
#print axioms cumulative_differential_equals_ceiling_span
#print axioms quadratic_ceiling_derivative_identity

end ZeroRegimentCalculus
