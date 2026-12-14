# Zero-Regiment Calculus

**Constructive continuum foundations from zero-free scale shells, the active zero-overlay operator ∂₀, and non-flat triadic geometry.**

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.14.0-blueviolet)](https://lean-lang.org)
[![Build](https://github.com/JackyReaps/zero-regiment-calculus/actions/workflows/lean.yml/badge.svg)](https://github.com/JackyReaps/zero-regiment-calculus/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25203436.svg)](https://doi.org/10.5281/zenodo.25203436)

---

## Overview

**Zero-Regiment Calculus (ZRC)** replaces the flat, infinitely fragmentable substrate of classical analysis and Diophantine geometry with **zero-free shells** `S_k = S₀ · bᵏ` and an **active zero-overlay operator** `∂₀(x, k) = (b·x, k+1)`. Zero is promoted from an element of the substrate to the boundary transition itself.

Three core results, all machine-verified in **zero-dependency Lean 4 core** (`sorry`-free, no Mathlib, standard core axioms only):

1. **Derived continuum** — the regiment proportional derivative `𝒟_ℛ` (a Jackson *q*-derivative at structural `q = b` on a geometric lattice) satisfies linearity, an exact power rule with `q`-integer coefficients `[m]_b`, Leibniz, integration by parts, and a discrete fundamental theorem — a complete one-variable calculus without division by zero or ungrounded limits.
2. **Anti-fragmentation conservation** — valuation depth is bounded by shell height (`v_p(x) ≤ log₂ S_k`); fixed truncation windows collapse all high multiplicities; the unpadded radical bound `c ≤ rad(abc)` fails in every shell with `S_k ≥ 64` via the coprime family `1 + (2^{6m} − 1) = 2^{6m}`.
3. **Non-flat triadic obstruction** — balanced trit registers carry an intrinsic curvature defect `Δ`; the Euclidean parallelogram identity fails by exactly `n(3 + 3Δ)`, growing strictly linearly in register width.

---

## Repository Layout

### Papers

| File | Purpose |
|---|---|
| `ZeroRegimentCalculus.md` | Full preprint manuscript |
| `README.md` | This file |
| `LICENSE` | Dual licensing: Apache-2.0 (code) / CC-BY-4.0 (manuscript) |

### Sector Documentation

| Doc | Content |
|---|---|
| [`docs/01_MATHEMATICAL_OBJECTS.md`](docs/01_MATHEMATICAL_OBJECTS.md) | Master reference of every object, operator, derivative, and invariant |
| [`docs/02_OPERATOR_THEORY.md`](docs/02_OPERATOR_THEORY.md) | ∂₀-shifted Leibniz algebra, summation by parts, iterated ∂₀, shell-coupled divergence |
| [`docs/03_METRIC_GEOMETRY.md`](docs/03_METRIC_GEOMETRY.md) | Polarization residual, non-additivity defect, non-embeddability, ultrametric gluing |
| [`docs/04_COMBINATORICS_HARMONICS.md`](docs/04_COMBINATORICS_HARMONICS.md) | Closed-form geometric shell sums, cumulative span, quadratic derivatives |

### Lean 4 Modules (zero Mathlib, `sorry`-free)

| Module | Imports | Formalizes |
|---|---|---|
| `ZeroRegimentCalculus.lean` | — (standalone) | Base calculus, anti-fragmentation, triadic metric (§2–§5 of the paper) |
| `ZeroRegimentOperatorTheory.lean` | `ZeroRegimentCalculus` | `docs/02` — Leibniz shift, summation by parts, iterated ∂₀ |
| `ZeroRegimentMetricGeometry.lean` | `ZeroRegimentCalculus` | `docs/03` — polarization defect, non-embeddability, ultrametric slack |
| `ZeroRegimentCombinatorics.lean` | `ZeroRegimentCalculus` | `docs/04` — geometric shell sums, cumulative span, quadratic derivative |

### Infrastructure

| File | Purpose |
|---|---|
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.14.0`) |
| `.github/workflows/lean.yml` | CI: typecheck ×4 + `sorry`-free + axiom audit on every push |
| `.zenodo.json` | Zenodo deposit metadata (authoritative for DOI records) |
| `CITATION.cff` | GitHub "Cite this repository" widget metadata |

---

## Verification

The Lean formalization is verified automatically on every push by the [`Lean 4 Verification`](https://github.com/JackyReaps/zero-regiment-calculus/actions/workflows/lean.yml) workflow. A passing run confirms:

- `lean` exits 0 on all four modules
- No `sorry` appears anywhere in the output
- Every `#print axioms` audit line lists only `propext`, `Classical.choice`, `Quot.sound`

### Verify locally

Requires [elan](https://github.com/leanprover/elan):

```bash
git clone https://github.com/JackyReaps/zero-regiment-calculus.git
cd zero-regiment-calculus
elan toolchain install $(cat lean-toolchain)
elan override set $(cat lean-toolchain)
lean ZeroRegimentCalculus.lean
lean ZeroRegimentOperatorTheory.lean
lean ZeroRegimentMetricGeometry.lean
lean ZeroRegimentCombinatorics.lean
```

Expected: exit code 0 on all four, no `sorry` warnings, and `#print axioms` audit listing only standard core axioms.

### Verify via web UI

1. Open the [Actions tab](https://github.com/JackyReaps/zero-regiment-calculus/actions)
2. Click the most recent **Lean 4 Verification** run
3. Open the `verify` job → expand **Typecheck all four modules**
4. Confirm the run is green and the axiom audit lines are clean

---

## Theorem Map

### Base module (`ZeroRegimentCalculus.lean`)

| Paper § | Preprint theorem | Lean 4 declaration |
|---|---|---|
| §2 (Def. 2.3) | Active zero-overlay operator `∂₀` | `ZeroRegiment.partialZero` |
| §2 (Prop. 2.4) | `∂₀` strictly injective without zero-collapse | `partialZero_injective` |
| §3 (Thm. 3.1) | Derived monotone continuum refinement | `zero_regiment_derives_monotone_refinement` |
| §3 (Thm. 3.3(3)) | Exact scale-linear invariance of `𝒟_ℛ` | `regiment_derivative_scale_linear` |
| §3 (Thm. 3.5(1)) | Discrete FTC (telescoping integral) | `discrete_ftc_telescoping` |
| §4 (Thm. 4.1) | Anti-fragmentation valuation bound | `anti_fragmentation_valuation_bound` |
| §4 (Thm. 4.2) | Fixed-window residue collapse | `witt_truncation_quotient_collapse` |
| §4 (Thm. 4.3) | Failure of scale-invariant radical bound | `finite_scale_domain_breaks_radical_bound` |
| §5 (Thm. 5.2) | Linear parallelogram discrepancy `n(3+3Δ)` | `multi_trit_parallelogram_defect_linear` |
| §5 (Cor. 5.3) | Non-embeddability for `n ≥ 1, Δ ≠ −1` | `multi_trit_breaks_euclidean_tensor_norm` |

### Operator Theory (`ZeroRegimentOperatorTheory.lean`)

| Docs § | Theorem | Lean 4 declaration |
|---|---|---|
| 02 §2.1 | Numerator shift identity | `leibniz_numerator_shift` |
| 02 §2.1 | Regiment Leibniz product rule | `regiment_leibniz_product_rule` |
| 02 §2.2 | Summation by parts | `summation_by_parts_shells` |
| 02 §3.1 | Iterated ∂₀ properties | `partialZeroIter_props` |
| 02 §3.1 | Differential scaling `ΔS_{k+m} = b^m · ΔS_k` | `shellDifferential_shift_scaling` |
| 02 §4.1 | Shell-coupled triadic discrepancy | `shell_coupled_triadic_discrepancy` |
| 02 §4.1 | Discrepancy amplification by `b` | `shell_triadic_discrepancy_amplification` |

### Metric Geometry (`ZeroRegimentMetricGeometry.lean`)

| Docs § | Theorem | Lean 4 declaration |
|---|---|---|
| 03 §1.1 | Single trit polarization defect | `single_trit_polarization_defect` |
| 03 §1.1 | Multi-trit polarization non-additivity | `multi_trit_polarization_defect_linear` |
| 03 §2.1 | No Euclidean inner product represents `‖·‖²_Δ` | `no_euclidean_inner_product_for_triadic_norm` |
| 03 §3.1 | Ultrametric–Archimedean gluing slack | `ultrametric_archimedean_gluing_slack` |

### Combinatorics & Harmonics (`ZeroRegimentCombinatorics.lean`)

| Docs § | Theorem | Lean 4 declaration |
|---|---|---|
| 04 §1.1 | Geometric shell series `(b−1)·Σ S_k = S_n − S_0` | `cumulative_ceiling_closed_form` |
| 04 §2.1 | Cumulative differential span | `cumulative_differential_equals_ceiling_span` |
| 04 §3.1 | Quadratic shell derivative `𝒟_ℛ(S_k²) = S_k(b+1)` | `quadratic_ceiling_derivative_identity` |

The remaining identities of Theorem 3.3 (parts 1, 2, 4, 5) and Theorem 3.5 (parts 2, 3) of the base paper are one-line consequences of the formalized core and are left as routine derivations over the same zero-dependency file.

---

## Citation

If you use Zero-Regiment Calculus in your work, please cite the Zenodo deposit:

```bibtex
@article{Dean2026ZRC,
  author       = {Dean, James (JackyReaps)},
  title        = {Zero-Regiment Calculus: Constructive Continuum Foundations from
                  Zero-Free Scale Shells, the Active Zero-Overlay Operator
                  $\partial_0$, and Non-Flat Triadic Geometry},
  year         = 2026,
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25203436},
  url          = {https://doi.org/10.5281/zenodo.25203436}
}
```

The DOI `10.5281/zenodo.25203436` resolves to the Zenodo preprint deposit.

---

## License

- **Code** (`ZeroRegimentCalculus.lean`, `ZeroRegimentOperatorTheory.lean`, `ZeroRegimentMetricGeometry.lean`, `ZeroRegimentCombinatorics.lean`, `.github/workflows/lean.yml`, `lean-toolchain`): **Apache-2.0**
- **Manuscript and docs** (`ZeroRegimentCalculus.md`, `docs/*.md`): **CC-BY-4.0**

See `LICENSE` for the full dual-licensing terms.
