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

The same zero-free geometry underwrites the **Collatz proof stack** in `collatz/`: a dual-closure architecture (upstream non-Peano `ZRSpace` foundation → enforced 1D `Nat` kernel → pure-`Nat` interface) formalized across 17 papers and companion Lean modules.

---

## Repository Structure

| Path | Contents |
|---|---|
| `docs/00_FOUNDATIONAL_CHARTER_AND_SYNTHESIS.md` | Charter: 4 ZRC principles and two-sided closure architecture |
| `docs/01_MATHEMATICAL_OBJECTS.md` | Master reference of mathematical objects, operators, invariants |
| `docs/02_OPERATOR_THEORY.md` | ∂₀-shifted Leibniz algebra, summation by parts, iterated ∂₀ |
| `docs/03_METRIC_GEOMETRY.md` | Polarization residual, non-additivity defect, ultrametric gluing |
| `docs/04_COMBINATORICS_HARMONICS.md` | Geometric shell sums, cumulative span, quadratic derivatives |
| `docs/05_ADVANCED_MATHEMATICAL_TOOLS.md` | Hierarchical Jacobian, LASL anchor, 45-cell screw, DAG shell graph |
| `foundation/` | `ZRSpace`, `reflect_involutive`, `peano_projection_not_injective` (2 Lean modules) |
| `collatz/` | 17 papers (`01`–`17`) + Lean Collatz proof stack + `ARCHITECTURE.md` |
| `ZeroRegiment*.lean` | 4 root Lean modules (Calculus, OperatorTheory, MetricGeometry, Combinatorics) |
| `ZeroRegimentCalculus.md` | Full preprint manuscript (continuum sector) |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.14.0`) |
| `.github/workflows/lean.yml` | CI: typecheck ×23 + `sorry`-free + axiom audit on every push |
| `.zenodo.json` | Zenodo deposit metadata (authoritative for DOI records) |
| `CITATION.cff` | GitHub "Cite this repository" widget metadata |

### Collatz stack (see also [`collatz/README.md`](collatz/README.md))

| Layer | Role |
|---|---|
| Papers `01`–`04` | Binary shells, Syracuse asymmetry, flattening projection, global confinement |
| Papers `05`–`09` | 2-adic cylinders, bit-lock, carry-lock, Lyapunov, hypercube transducer |
| Papers `10`–`14` | Infinite hypercube, affine cutoff, carry-sync, fuel descent, boundary handoff |
| Paper `15` | Synthesis layer (`15_SYNTHESIS_DRUM_RESIDUAL.md`) — drum residual energy & handoff squeeze |
| Papers `16`–`17` | Twin-head screw steering; strict 1D enforced closure (`Admissible1D`) |
| `collatz/ARCHITECTURE.md` | Dual-closure system map (foundation → enforced 1D → pure-`Nat`) |

---

## Verification

**Primary Collatz-sector entry point:** [`ZRCClosure.lean`](ZRCClosure.lean)

```bash
LEAN_PATH="$(pwd)/foundation:$(pwd)/collatz" lean ZRCClosure.lean
```

This file `#check`s / `#print axioms` only theorems that are currently green:

| Result | Axioms |
|--------|--------|
| `reflect_involutive`, `canonicalBridgeSeed_closed` | `[]` |
| `peano_projection_not_injective`, witness-erasure theorems | `[]` |
| `three_mod4_streak_exits_to_one_mod4` | `[propext, Quot.sound]` |

##Architectural stance: unprojected 1D Peano folding is not the independent target once `peano_projection_not_injective` is in place. Optional classical adapters live under `collatz/` (`CollatzStatement.lean`, `ZeroRegimentLift.lean`) and remain parametric by design.

##Verified unconditional in CI (`0` hypotheses, `0` `sorryAx`, standard Lean core axioms only): `ZeroRegimentEnforced1D.lean` (`canonical_unconditional`) and `ZeroRegimentZRSpaceBridge.lean` (`syracuseProjected1D_unconditional`), surfaced directly in `ZRCClosure.lean`.

### Full local check

Requires [elan](https://github.com/leanprover/elan):

```bash
git clone https://github.com/JackyReaps/zero-regiment-calculus.git
cd zero-regiment-calculus
elan toolchain install $(cat lean-toolchain)
elan override set $(cat lean-toolchain)

# Honest top-level Collatz audit
LEAN_PATH="$(pwd)/foundation:$(pwd)/collatz" lean ZRCClosure.lean

# Root continuum modules (4)
lean ZeroRegimentCalculus.lean
lean ZeroRegimentOperatorTheory.lean
lean ZeroRegimentMetricGeometry.lean
lean ZeroRegimentCombinatorics.lean

# Full stack (matches CI): foundation + collatz + root
export LEAN_PATH="$(pwd):$(pwd)/foundation:$(pwd)/collatz"
# Prefer the Actions workflow for the complete 23-module audit, or lean each target under LEAN_PATH.
```

Expected: exit code 0, no `sorry` warnings, and `#print axioms` audits listing only standard core axioms.

### Verify via web UI

1. Open the [Actions tab](https://github.com/JackyReaps/zero-regiment-calculus/actions)
2. Click the most recent **Lean 4 Verification** run
3. Open the `verify` job → expand **Typecheck all 23 modules**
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

- **Code** (`ZeroRegimentCalculus.lean`, `ZeroRegimentOperatorTheory.lean`, `ZeroRegimentMetricGeometry.lean`, `ZeroRegimentCombinatorics.lean`, `foundation/*.lean`, `collatz/*.lean`, `.github/workflows/lean.yml`, `lean-toolchain`): **Apache-2.0**
- **Manuscript and docs** (`ZeroRegimentCalculus.md`, `docs/*.md`, `collatz/*.md`): **CC-BY-4.0**

See `LICENSE` for the full dual-licensing terms.
