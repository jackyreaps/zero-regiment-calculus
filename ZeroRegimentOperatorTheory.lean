import ZeroRegimentCalculus

/-!
# ZeroRegimentOperatorTheory: ∂₀-Shifted Leibniz Algebra, Summation by Parts, and Iterated Shell Transitions

Intentionally `sorry`-free, pure Lean 4 core (`leanprover/lean4:v4.14.0`).
Imports `ZeroRegimentCalculus` (base module, DOI: `10.5281/zenodo.25203436`).
Formalizes §2 of `docs/02_OPERATOR_THEORY.md`.
-/

open ZeroRegimentCalculus

namespace ZeroRegimentCalculus

/-! ### Forward Shift & Numerator Difference -/

/-- `σF(k) = F(k+1)`: forward shift operator on shell observables. -/
def sigmaShift (F : Nat → Int) : Nat → Int := fun k => F (k + 1)

/-- `δF(k) = F(k+1) - F(k)`: numerator forward difference. -/
def deltaForward (F : Nat → Int) : Nat → Int := fun k => F (k + 1) - F k

/-- **Theorem 2.1 (Numerator Shift Identity):**
    `δ(F·G)(k) = F(k+1)·δG(k) + G(k)·δF(k)` without division. -/
theorem leibniz_numerator_shift (F G : Nat → Int) (k : Nat) :
    deltaForward (fun j => F j * G j) k =
      F (k + 1) * deltaForward G k + G k * deltaForward F k := by
  unfold deltaForward
  rw [Int.mul_sub (F (k + 1)) (G (k + 1)) (G k),
      Int.mul_sub (G k) (F (k + 1)) (F k)]
  have h1 : F (k + 1) * G k = G k * F (k + 1) := Int.mul_comm _ _
  have h2 : F k * G k = G k * F k := Int.mul_comm _ _
  rw [h1, h2]
  omega

/-- **Theorem 2.1 (Regiment Leibniz Product Rule):** with divisor witnesses. -/
theorem regiment_leibniz_product_rule (reg : ZeroRegiment) (F G : Nat → Int) (k : Nat)
    (hF : (reg.shellDifferential k : Int) ∣ (F (k + 1) - F k))
    (hG : (reg.shellDifferential k : Int) ∣ (G (k + 1) - G k)) :
    reg.regimentDerivative (fun j => F j * G j) k =
      F (k + 1) * reg.regimentDerivative G k + G k * reg.regimentDerivative F k := by
  unfold ZeroRegiment.regimentDerivative
  have hL := leibniz_numerator_shift F G k
  unfold deltaForward at hL
  have hdNe : (reg.shellDifferential k : Int) ≠ 0 := by
    have := (zero_regiment_derives_monotone_refinement reg k).2.2.2
    omega
  obtain ⟨mF, hmF⟩ := hF
  obtain ⟨mG, hmG⟩ := hG
  have hLHS : F (k + 1) * G (k + 1) - F k * G k =
      (reg.shellDifferential k : Int) * (F (k + 1) * mG + G k * mF) := by
    rw [hL, hmG, hmF]
    rw [Int.mul_left_comm (F (k + 1)), Int.mul_left_comm (G k)]
    rw [Int.mul_add]
  have hδG : G (k + 1) - G k = (reg.shellDifferential k : Int) * mG := hmG
  have hδF : F (k + 1) - F k = (reg.shellDifferential k : Int) * mF := hmF
  have hDivG : (reg.shellDifferential k : Int) * mG / (reg.shellDifferential k : Int) = mG := by
    rw [Int.mul_comm (reg.shellDifferential k : Int) mG]
    exact Int.mul_ediv_cancel mG hdNe
  have hDivF : (reg.shellDifferential k : Int) * mF / (reg.shellDifferential k : Int) = mF := by
    rw [Int.mul_comm (reg.shellDifferential k : Int) mF]
    exact Int.mul_ediv_cancel mF hdNe
  rw [hLHS, hδG, hδF, hDivG, hDivF]
  rw [Int.mul_comm (reg.shellDifferential k : Int) (F (k + 1) * mG + G k * mF)]
  exact Int.mul_ediv_cancel _ hdNe

/-! ### Telescoping & Summation by Parts -/

/-- Sum of `δF(k)` from `k = 0` to `n-1`. -/
def shellSumDelta (F : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => shellSumDelta F n + deltaForward F n

/-- **Theorem 2.2 helper:** telescoping identity `Σ δF(k) = F(n) − F(0)`. -/
theorem shellSum_forwardDiff_telescoping (F : Nat → Int) (n : Nat) :
    shellSumDelta F n = F n - F 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold shellSumDelta
    rw [ih]
    unfold deltaForward
    omega

/-- Sum of `F(k+1) · δG(k)` from `k = 0` to `n-1`. -/
def sumWeightedDelta (F G : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumWeightedDelta F G n + F (n + 1) * deltaForward G n

/-- Sum of `G(k) · δF(k)` from `k = 0` to `n-1`. -/
def sumRevWeightedDelta (F G : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRevWeightedDelta F G n + G n * deltaForward F n

/-- **Theorem 2.2 (Discrete Summation by Parts Across Shells).** -/
theorem summation_by_parts_shells (F G : Nat → Int) (n : Nat) :
    sumWeightedDelta F G n =
      F n * G n - F 0 * G 0 - sumRevWeightedDelta F G n := by
  induction n with
  | zero => unfold sumWeightedDelta sumRevWeightedDelta; simp
  | succ k ih =>
    unfold sumWeightedDelta sumRevWeightedDelta
    rw [ih]
    have h := leibniz_numerator_shift F G k
    have hDef : deltaForward (fun j => F j * G j) k = F(k+1)*G(k+1) - F(k)*G(k) := rfl
    have h1 : F (k+1) * G (k+1) - F k * G k =
        F (k + 1) * deltaForward G k + G k * deltaForward F k := by
      rw [← hDef]; exact h
    have hFg : F (k + 1) * G (k + 1) =
        F k * G k + F (k + 1) * deltaForward G k + G k * deltaForward F k := by
      omega
    rw [hFg]
    omega

/-! ### Iterated ∂₀ and Shell Capacity Scaling -/

/-- `m`-fold composition of `∂₀`: `∂₀^m(st)`. -/
def partialZeroIter (reg : ZeroRegiment) : Nat → OverlayState reg → OverlayState reg
  | 0, st => st
  | m + 1, st => reg.partialZero (partialZeroIter reg m st)

/-- **Theorem 3.1 (Iterated ∂₀ Properties):**
    `∂₀^m(x, k)` advances level by `m` and multiplies value by `b^m`. -/
theorem partialZeroIter_props (reg : ZeroRegiment) (m : Nat) (st : OverlayState reg) :
    (partialZeroIter reg m st).level = st.level + m ∧
    (partialZeroIter reg m st).val = reg.scaleFactor ^ m * st.val := by
  induction m generalizing st with
  | zero => exact ⟨rfl, by simp [partialZeroIter]⟩
  | succ k ih =>
    show (reg.partialZero (partialZeroIter reg k st)).level = st.level + (k + 1) ∧
         (reg.partialZero (partialZeroIter reg k st)).val = reg.scaleFactor ^ (k + 1) * st.val
    have hpk := ih st
    refine ⟨?_, ?_⟩
    · show (partialZeroIter reg k st).level + 1 = st.level + (k + 1)
      rw [hpk.1]; omega
    · show reg.scaleFactor * (partialZeroIter reg k st).val = reg.scaleFactor ^ (k + 1) * st.val
      rw [hpk.2, Nat.pow_succ]; ac_rfl

/-- **Theorem 3.1 (Differential Scaling Law):** `ΔS_{k+m} = b^m · ΔS_k`. -/
theorem shellDifferential_shift_scaling (reg : ZeroRegiment) (k m : Nat) :
    reg.shellDifferential (k + m) = reg.scaleFactor ^ m * reg.shellDifferential k := by
  have hkm := (zero_regiment_derives_monotone_refinement reg (k + m)).2.2.1
  have hk := (zero_regiment_derives_monotone_refinement reg k).2.2.1
  rw [hkm, hk]
  unfold ZeroRegiment.shellCeiling
  rw [Nat.pow_add]
  ac_rfl

/-! ### Shell-Coupled Triadic Curvature -/

/-- **Theorem 4.1 (Shell-Coupled Triadic Discrepancy).** -/
theorem shell_coupled_triadic_discrepancy (reg : ZeroRegiment) (k : Nat) (Δ : Int) :
    (2 * registerCurvedNormSq Δ (uniformPosRegister (reg.shellCeiling k)) +
     2 * registerCurvedNormSq Δ (uniformPosRegister (reg.shellCeiling k))) -
    (registerCurvedNormSq Δ (registerAdd (uniformPosRegister (reg.shellCeiling k))
        (uniformPosRegister (reg.shellCeiling k))) +
     registerCurvedNormSq Δ (registerSub (uniformPosRegister (reg.shellCeiling k))
        (uniformPosRegister (reg.shellCeiling k))))
    = (reg.shellCeiling k : Int) * (3 + 3 * Δ) := by
  exact multi_trit_parallelogram_defect_linear Δ (reg.shellCeiling k)

/-- **Theorem 4.1 (Exponential Shell-Coupled Discrepancy Amplification).** -/
theorem shell_triadic_discrepancy_amplification (reg : ZeroRegiment) (k : Nat) (Δ : Int) :
    (reg.shellCeiling (k + 1) : Int) * (3 + 3 * Δ) =
      (reg.scaleFactor : Int) * ((reg.shellCeiling k : Int) * (3 + 3 * Δ)) := by
  have hNext : reg.shellCeiling (k + 1) = reg.shellCeiling k * reg.scaleFactor := by
    unfold ZeroRegiment.shellCeiling
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  rw [hNext, Int.ofNat_mul]
  ac_rfl

/-! ### Core Axiom Audit -/
#print axioms leibniz_numerator_shift
#print axioms regiment_leibniz_product_rule
#print axioms shellSum_forwardDiff_telescoping
#print axioms summation_by_parts_shells
#print axioms partialZeroIter_props
#print axioms shellDifferential_shift_scaling
#print axioms shell_coupled_triadic_discrepancy
#print axioms shell_triadic_discrepancy_amplification

end ZeroRegimentCalculus
