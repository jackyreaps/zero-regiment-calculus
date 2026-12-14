import ZeroRegimentCalculus

/-!
# ZeroRegimentMetricGeometry: Polarization Defect, Non-Bilinearity, and Ultrametric Gluing Slack

Intentionally `sorry`-free, pure Lean 4 core (`leanprover/lean4:v4.14.0`).
Imports `ZeroRegimentCalculus` (base module, DOI: `10.5281/zenodo.25203436`).
Formalizes §1–§3 of `docs/03_METRIC_GEOMETRY.md`.
-/

open ZeroRegimentCalculus

namespace ZeroRegimentCalculus

/-! ### Polarization Numerator on T^n -/

/-- Per-register polarization numerator: `P_Δ(u, v) = ‖u ⊕ v‖²_Δ − ‖u ⊖ v‖²_Δ`. -/
def registerPolarization (Δ : Int) : List Trit → List Trit → Int
  | [], [] => 0
  | u :: us, v :: vs =>
      (triadicCurvedNormSq Δ (Trit.add u v) - triadicCurvedNormSq Δ (Trit.sub u v))
      + registerPolarization Δ us vs
  | [], _ => 0
  | _, [] => 0

/-- **Theorem 1.1 (Single Trit Polarization Defect):**
    `P_Δ(u⊕u, v) − 2·P_Δ(u, v) = −(3 + 3Δ)` for `u = v = +1`. -/
theorem single_trit_polarization_defect (Δ : Int) :
    let u := Trit.pos
    let v := Trit.pos
    (triadicCurvedNormSq Δ (Trit.add (Trit.add u v) v)
      - triadicCurvedNormSq Δ (Trit.sub (Trit.add u v) v))
      - 2 * (triadicCurvedNormSq Δ (Trit.add u v)
        - triadicCurvedNormSq Δ (Trit.sub u v))
    = -(3 + 3 * Δ) := by
  intro u v
  have e1 : Trit.add Trit.pos Trit.pos = Trit.neg := rfl
  have e2 : Trit.sub Trit.pos Trit.pos = Trit.zero := by decide
  have e3 : Trit.add Trit.neg Trit.pos = Trit.zero := by decide
  have e4 : Trit.sub Trit.neg Trit.pos = Trit.pos := by decide
  show (triadicCurvedNormSq Δ (Trit.add Trit.neg Trit.pos)
      - triadicCurvedNormSq Δ (Trit.sub Trit.neg Trit.pos))
      - 2 * (triadicCurvedNormSq Δ (Trit.add Trit.pos Trit.pos)
        - triadicCurvedNormSq Δ (Trit.sub Trit.pos Trit.pos)) = -(3 + 3 * Δ)
  rw [e1, e2, e3, e4]
  have hSqPos : triadicCurvedNormSq Δ Trit.pos = 1 + Δ := by
    unfold triadicCurvedNormSq Trit.toInt; simp
  have hSqNeg : triadicCurvedNormSq Δ Trit.neg = 1 + Δ := by
    unfold triadicCurvedNormSq Trit.toInt; simp
  have hSqZero : triadicCurvedNormSq Δ Trit.zero = 0 := by
    unfold triadicCurvedNormSq Trit.toInt; simp
  rw [hSqPos, hSqNeg, hSqZero]
  omega

/-- **Theorem 1.1 (Multi-Trit Polarization Non-Additivity):**
    `P_Δ(u⊕u, v) − 2·P_Δ(u, v) = −n·(3 + 3Δ)` on `u = v = (+1, …, +1)`. -/
theorem multi_trit_polarization_defect_linear (Δ : Int) (n : Nat) :
    registerPolarization Δ
      (registerAdd (uniformPosRegister n) (uniformPosRegister n))
      (uniformPosRegister n)
      - 2 * registerPolarization Δ (uniformPosRegister n) (uniformPosRegister n)
    = -(n : Int) * (3 + 3 * Δ) := by
  induction n with
  | zero => simp [uniformPosRegister, registerAdd, registerPolarization]
  | succ k ih =>
    have hSqPos : triadicCurvedNormSq Δ Trit.pos = 1 + Δ := by
      unfold triadicCurvedNormSq Trit.toInt; simp
    have hSqNeg : triadicCurvedNormSq Δ Trit.neg = 1 + Δ := by
      unfold triadicCurvedNormSq Trit.toInt; simp
    have hSqZero : triadicCurvedNormSq Δ Trit.zero = 0 := by
      unfold triadicCurvedNormSq Trit.toInt; simp
    have hpp : Trit.add Trit.pos Trit.pos = Trit.neg := rfl
    have hsub_pp : Trit.sub Trit.pos Trit.pos = Trit.zero := by decide
    have hpn : Trit.add Trit.neg Trit.pos = Trit.zero := by decide
    have hsub_np : Trit.sub Trit.neg Trit.pos = Trit.pos := by decide
    show registerPolarization Δ
        (registerAdd (uniformPosRegister (k+1)) (uniformPosRegister (k+1)))
        (uniformPosRegister (k+1))
        - 2 * registerPolarization Δ
          (uniformPosRegister (k+1)) (uniformPosRegister (k+1))
        = -((k+1 : Nat) : Int) * (3 + 3 * Δ)
    have hP1 : registerPolarization Δ
        (registerAdd (uniformPosRegister (k+1)) (uniformPosRegister (k+1)))
        (uniformPosRegister (k+1))
        = -(1 + Δ) + registerPolarization Δ
            (registerAdd (uniformPosRegister k) (uniformPosRegister k))
            (uniformPosRegister k) := by
      show registerPolarization Δ
          (registerAdd (Trit.pos :: uniformPosRegister k)
            (Trit.pos :: uniformPosRegister k))
          (Trit.pos :: uniformPosRegister k) = _
      unfold registerAdd
      rw [hpp]
      unfold registerPolarization
      rw [hpn, hsub_np, hSqZero, hSqPos]
      omega
    have hP2 : registerPolarization Δ
        (uniformPosRegister (k+1)) (uniformPosRegister (k+1))
        = (1 + Δ) + registerPolarization Δ
            (uniformPosRegister k) (uniformPosRegister k) := by
      show registerPolarization Δ
          (Trit.pos :: uniformPosRegister k)
          (Trit.pos :: uniformPosRegister k) = _
      unfold registerPolarization
      rw [hpp, hsub_pp, hSqNeg, hSqZero]
      omega
    rw [hP1, hP2, ih]
    have hcast : ((k+1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast]
    omega

/-! ### Non-Representability as Euclidean Inner Product -/

/-- **Theorem 2.1 (No Euclidean Inner Product Represents ‖·‖²_Δ):**
    For `n ≥ 1` and `Δ ≠ −1`, no squared norm agreeing with `‖z‖²_Δ` can obey the
    parallelogram law on `T^n`. -/
theorem no_euclidean_inner_product_for_triadic_norm (Δ : Int) (n : Nat)
    (hn : 1 ≤ n) (hΔ : Δ ≠ -1) :
    ¬ ∃ N : List Trit → Int,
      (∀ z, N z = registerCurvedNormSq Δ z) ∧
      (∀ x y : List Trit, N (registerAdd x y) + N (registerSub x y) = 2 * N x + 2 * N y) := by
  intro ⟨N, hN1, hN2⟩
  have h := hN2 (uniformPosRegister n) (uniformPosRegister n)
  rw [hN1, hN1, hN1, hN1] at h
  have hBreak := multi_trit_breaks_euclidean_tensor_norm Δ n hn hΔ
  exact hBreak h

/-! ### Ultrametric–Archimedean Gluing Slack -/

/-- **Theorem 3.1 (Ultrametric-Archimedean Gluing Slack):**
    In a symmetric ultrametric space, a midpoint within radius `r` of `p₁` is strictly
    outside radius `r` of any `p₂` with `d(p₁, p₂) > r`. -/
theorem ultrametric_archimedean_gluing_slack
    {X : Type*} (d : X → X → Nat) (p1 p2 mid : X) (r : Nat)
    (hSym : ∀ x y, d x y = d y x)
    (hUltra : ∀ x y z, d x z ≤ max (d x y) (d y z))
    (hDistinct : r < d p1 p2)
    (hMidNear : d p1 mid ≤ r) :
    r < d p2 mid := by
  by_contra h
  have hLe : d p2 mid ≤ r := Nat.le_of_not_lt h
  have hUltraApply : d p1 p2 ≤ max (d p1 mid) (d mid p2) := hUltra p1 mid p2
  have hSymMid : d mid p2 = d p2 mid := hSym mid p2
  have hMaxLe : max (d p1 mid) (d mid p2) ≤ r := by
    by_cases hc : d p1 mid ≤ d mid p2
    · rw [max_eq_right hc]; exact hLe
    · rw [max_eq_left (by omega : d mid p2 ≤ d p1 mid)]; exact hMidNear
  omega

/-! ### Core Axiom Audit -/
#print axioms single_trit_polarization_defect
#print axioms multi_trit_polarization_defect_linear
#print axioms no_euclidean_inner_product_for_triadic_norm
#print axioms ultrametric_archimedean_gluing_slack

end ZeroRegimentCalculus
