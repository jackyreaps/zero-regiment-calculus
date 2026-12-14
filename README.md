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

| File | Purpose |
|---|---|
| `ZeroRegimentCalculus.lean` | Complete 1-to-1 formalization of Sections 2–5 (zero Mathlib imports) |
| `ZeroRegimentCalculus.md` | Full preprint manuscript |
| `README.md` | This file |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.14.0`) |
| `.github/workflows/lean.yml` | CI: typecheck + `sorry`-free + axiom audit on every push |
| `.zenodo.json` | Zenodo deposit metadata (authoritative for DOI records) |
| `CITATION.cff` | GitHub "Cite this repository" widget metadata |
| `LICENSE` | Dual licensing: Apache-2.0 (code) / CC-BY-4.0 (manuscript) |

---

## Verification

The Lean formalization is verified automatically on every push by the [`Lean 4 Verification`](https://github.com/JackyReaps/zero-regiment-calculus/actions/workflows/lean.yml) workflow. A passing run confirms:

- `lean ZeroRegimentCalculus.lean` exits 0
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
```

Expected: exit code 0, no `sorry` warnings, and a `#print axioms` audit listing only the three standard core axioms.

### Verify via the web UI

No local setup needed:

1. Open the [Actions tab](https://github.com/JackyReaps/zero-regiment-calculus/actions)
2. Click the most recent **Lean 4 Verification** run
3. Open the `verify` job → expand **Typecheck ZeroRegimentCalculus.lean**
4. Confirm the run is green and the axiom audit lines are clean

---

## Theorem Map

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

The remaining identities of Theorem 3.3 (parts 1, 2, 4, 5) and Theorem 3.5 (parts 2, 3) are one-line consequences of the formalized core and are left as routine derivations over the same zero-dependency file.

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

- **Code** (`ZeroRegimentCalculus.lean`, `.github/workflows/lean.yml`, `lean-toolchain`): **Apache-2.0**
- **Manuscript** (`ZeroRegimentCalculus.md`): **CC-BY-4.0**

See `LICENSE` for the full dual-licensing terms.
