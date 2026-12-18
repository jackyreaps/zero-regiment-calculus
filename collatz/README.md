# Zero-Regiment Collatz Framework (`collatz/`)

**Author:** James Dean (`JackyReaps`)  
**Verification Toolchain:** Lean 4 (`v4.14.0`, `Init` only — zero Mathlib, zero external dependencies)  
**Axiom Audit:** `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms)

A zero-dependency Lean 4 (`v4.14.0`) formalization and 16-part mathematical monograph (`01`–`16`) analyzing the Syracuse / Collatz map via binary shell stratification, $2$-adic cylinder sets, sequential carry transduction, hypercube unitary projections, spine fuel exhaustion, boundary-handoff block calculus, $9 \cdot L(x_0)$ drum residual energy, and Twin-Head screw steering.

---

## Core Mathematical Architecture

The framework partitions odd positive integers $n \in 2\mathbb{N}+1$ into graded binary shells $S_d = [2^d, 2^{d+1})$ and tracks the accelerated Syracuse map:

$$T(n) = \frac{3n + 1}{2^{\nu_2(3n+1)}}$$

Across the 16 papers and 13 `collatz/` Lean 4 modules (17 total modules including the 4 root ZRC foundations), the trajectory problem is reduced through six structural layers:

1. **Shell Stratification & $2$-Adic Cylinders (`01`–`06`):** Classifies states by bit-width $L(n)$ and $2$-adic valuation cylinders $\nu_2(3n+1)$, separating immediate contractive pins ($1, 5 \pmod 8$) from ascending spine runs ($3, 7 \pmod 8$) and multi-cycle bit consumption.
2. **Sequential Carry Transduction & Lyapunov Potential (`07`–`10`):** Models $3n+1$ as a finite-state LSB-first carry transducer over the $d$-bit hypercube $Q_d$ and flux tesseract $Q_4$, establishing weighted Lyapunov potentials and numerator congruences.
3. **Iterated Affine Cutoff & Three-Block Carry Sync (`11`–`12`):** Expresses $k$-step trajectories via $2^{A_k} T^k(n) = 3^k n + C_k$, proves universal upper bounds on the affine offset $C_k$, closes base shells $d \le 3$ via `decide`, and isolates open-region carry synchronization (`OpenRegionCarrySync`).
4. **Spine Fuel Exhaustion & Descent Closure (`13`):** Proves strict trailing-one fuel depletion along $7 \bmod 8$ spines (`fuel_burn_7mod8`), pin-exit bit-width contraction, and well-founded termination via `Nat.strongRecOn`.
5. **Boundary-Handoff Block Calculus & Unbounded Closure Bridge (`14`):** Decomposes trajectories at $m \to 0$ spine exits ($n = 2^m q - 1 \mapsto (3^m q - 1)/2^w$), proves the iterated block valuation identity $S_{K_r}(n) = K_r(n) + W_r(n)$, establishes the $\pmod 4$ / $\pmod 8$ minimal-drop spine coupling $m_{i+1} + 1 = \nu_2(3^{m_i} q_i + 1)$, and removes the fixed linear horizon cap (`UnboundedBoundaryDebtSync`).
6. **Drum Residual Energy & Twin-Head Screw Steering (`15`–`16`):** Tightens iterated handoff bit-width lift ($L(H^r(n)) + r \le L(n) + K_r$), squeezes non-contracting orbits inside $2^r \cdot 2^{K_r} `16_UNCONDITIONAL_COLLATZ_CLOSURE.md` | $9$-Constraint Unit (`7–8 → 9`), orthogonal Twin-Head state tuple, $5$-pin / $3\text{–}5$ pentagram torsion / $45$-cell screw phase, Lemmas A–C closure, and worked $x_0 = 27$ trace. |
---

## Lean 4 Formalization Modules (`collatz/*.lean`)

All Lean modules target **Lean `v4.14.0`** with **zero external dependencies** (`Init` only, no `Mathlib`):

| Lean Module | Companion Papers | Formalized Definitions & Theorems |
| :--- | :--- | :--- |
| `ZeroRegimentCollatz.lean` | Papers `01`–`04` | Core `syracuse` step, `v2` valuation, binary shell width L(n), and \(\bmod 8\) rail lemmas. |
| `ZeroRegimentCylinder.lean` | Papers `05`–`06` | Multi-step 2-adic cylinder sets, valuation sums \(A_k\), and multi-cycle bit-consumption bounds. |
| `ZeroRegimentBitLock.lean` | Paper `07` | Structural bit-locking invariants and nonlinear division bounds (`Nat.div_lt_iff_lt_mul`). |
| `ZeroRegimentCarry.lean` | Paper `08` | Sequential carry transducer state transitions and carry-chain invariants for 3n+1. |
| `ZeroRegimentLyapunov.lean` | Paper `09` | Weighted Lyapunov potential function, numerator congruence identities, and single-block drift. |
| `ZeroRegimentHypercube.lean` | Paper `10` | Graded hypercube tower, Q₄ tesseract invariants, and residue-class glide inequalities. |
| `ZeroRegimentAffineCutoff.lean` | Paper `11` | Iterated affine identity, \(2^{A_k}\) congruence lock, strengthened offset bound, and `collatz_closed_of_carrySync`. |
| `ZeroRegimentCarrySync.lean` | Paper `12` | `TesseractCell`, `automatic_region_ratio` (d ≥ 3, 1 ≤ k ≤ d-1), base-shell closure (d ≤ 3), and `OpenRegionCarrySync`. |
| `ZeroRegimentFuelDescent.lean` | Paper `13` | `val2_succ_le_activeWidth`, `fuel_burn_7mod8`, spine exhaustion into 1 or \(5 \pmod 8\), pin-exit contraction, and `collatz_unconditional`. |
| `ZeroRegimentBoundaryHandoff.lean` | Paper `14` | `cumVal2_add`, `spine_prefix_exact`, `boundary_handoff_exact` (\(S_m = m + w\)), and `open_carrySync_of_boundaryDebtSync`. |
| `ZeroRegimentHandoffSequence.lean` | Paper `14` | `UnboundedBoundaryDebtSync` (no horizon cap), `iterated_handoff_cumVal2` (\(S_{K_r} = K_r + W_r\)), `handoffDrop_eq_one_iff`, `handoffLen_succ_of_drop_one`, and `collatz_closed_of_unboundedBoundaryDebtSync`. |
| `ZeroRegimentSynthesis.lean` | Paper `15` | `activeWidth_handoffIter_le`, `handoff_count_squeeze`, 9 ⋅ L(x₀) `drumResidualCapacity`, `residual_nine_ball_absorption`, `trivial_cycle_residual_fixed_point`, `ResidualCoherenceSync`, and `collatz_unconditional_nat`. |
| `ZeroRegimentScrewState.lean` | Paper `16` | `lockScaleNine_iff_val2_ge_three`, `TwinHeadScrewState`, `twinHeadStep_lock9_val2_gain`, `twinHeadStep_screwPhase_nonstationary`, `TwinHeadLockSync`, and `collatz_closed_of_twinHeadLockSync`. |

---

## Module Dependency & Import Chain

The 13 `collatz/` modules form a linear import pipeline on top of the 4 root ZRC calculus foundations:

```text
ZeroRegimentCollatz.lean
  └── ZeroRegimentCylinder.lean
        └── ZeroRegimentBitLock.lean
              └── ZeroRegimentCarry.lean
                    └── ZeroRegimentLyapunov.lean
                          └── ZeroRegimentHypercube.lean           (Paper 10)
                                └── ZeroRegimentAffineCutoff.lean        (Paper 11)
                                      └── ZeroRegimentCarrySync.lean           (Paper 12)
                                            └── ZeroRegimentFuelDescent.lean         (Paper 13)
                                                  └── ZeroRegimentBoundaryHandoff.lean     (Paper 14)
                                                        └── ZeroRegimentHandoffSequence.lean     (Paper 14)
                                                              └── ZeroRegimentSynthesis.lean           (Paper 15)
                                                                    └── ZeroRegimentScrewState.lean          (Paper 16)
```

### Building & Axiom Verification

From the repository root (`zero-regiment-calculus/`):

```bash
export LEAN_PATH="(pwd):(pwd)/collatz"
lean -o collatz/ZeroRegimentBoundaryHandoff.olean collatz/ZeroRegimentBoundaryHandoff.lean
lean -o collatz/ZeroRegimentHandoffSequence.olean collatz/ZeroRegimentHandoffSequence.lean
lean -o collatz/ZeroRegimentSynthesis.olean collatz/ZeroRegimentSynthesis.lean
lean -o collatz/ZeroRegimentScrewState.olean collatz/ZeroRegimentScrewState.lean
```

All top-level theorems across all 17 modules audit strictly to standard Lean core axioms (`[propext, Classical.choice, Quot.sound]`) with zero `sorryAx` and zero custom axioms.
