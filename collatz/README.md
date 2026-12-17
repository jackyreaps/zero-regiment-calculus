# Zero-Regiment Collatz Framework (`collatz/`)

A zero-dependency Lean 4 (`v4.14.0`) formalization and 13-part mathematical monograph (`01`–`13`) analyzing the Syracuse / Collatz map via binary shell stratification, 2-adic cylinder sets, sequential carry transduction, hypercube unitary projections, and spine fuel exhaustion.

---

## Core Mathematical Architecture

The framework partitions odd positive integers \(n \in 2\mathbb{N}+1\) into graded binary shells \(S_d = [2^d, 2^{d+1})\) and tracks the accelerated Syracuse map:

\[T(n) = \frac{3n + 1}{2^{\nu_2(3n+1)}}\]

Across the 13 papers and 9 Lean 4 modules, the trajectory problem is reduced through four structural layers:

1. **Shell Stratification & 2-Adic Cylinders (`01`–`06`):** Classifies states by bit-width \(L(n)\) and 2-adic valuation cylinders \(\nu_2(3n+1)\), separating immediate contractive pins (\(1, 5 \pmod 8\)) from ascending spine runs (\(3, 7 \pmod 8\)) and multi-cycle bit consumption.
2. **Sequential Carry Transduction & Lyapunov Potential (`07`–`10`):** Models \(3n+1\) as a finite-state LSB-first carry transducer over the \(d\)-bit hypercube \(Q_d\) and flux tesseract \(Q_4\), establishing weighted Lyapunov potentials and numerator congruences.
3. **Iterated Affine Cutoff & Three-Block Carry Sync (`11`–`12`):** Expresses \(k\)-step trajectories via \(2^{A_k} T^k(n) = 3^k n + C_k\), proves universal upper bounds on the affine offset \(C_k\), closes base shells \(d \le 3\) via `decide`, and isolates open-region carry synchronization (`OpenRegionCarrySync`).
4. **Spine Fuel Exhaustion & Descent Closure (`13`):** Proves strict trailing-one fuel depletion along \(7 \pmod 8\) spines (`bounded_7mod8_run`), pin-exit bit-width contraction, and well-founded termination via `Nat.strongRecOn`.

---

## Monograph Index (`01`–`13`)

| # | File | Core Scope |
| :--- | :--- | :--- |
| **01** | `01_BINARY_SHELL_HIERARCHY.md` | Binary shell partition \(S_d = [2^d, 2^{d+1})\), bit-width function \(L(n)\), and shell boundary inequalities. |
| **02** | `02_SYRACUSE_ASYMMETRY_2ADIC.md` | Accelerated Syracuse operator \(T(n)\), 2-adic valuation \(\nu_2(3n+1)\), and odd-parity invariance. |
| **03** | `03_FLATTENING_PROJECTION.md` | Modular residue projection onto \(\bmod 8\) rails and contraction of \(1, 5 \pmod 8\) pins. |
| **04** | `04_GLOBAL_CONFINEMENT.md` | Global trajectory confinement bounds and shell ceiling reflection invariants. |
| **05** | `05_MULTI_STEP_2ADIC_CYLINDERS.md` | Multi-step parity vectors and 2-adic cylinder set partitions for iterated Syracuse blocks. |
| **06** | `06_MULTI_CYCLE_BIT_CONSUMPTION.md` | Net bit-consumption accounting across multi-cycle blocks and drift thresholds. |
| **07** | `07_DIMENSIONAL_CURVATURE_CLOSURE.md` | Dimensional curvature constraints on ascending branches and structural bit-locking. |
| **08** | `08_HYPERCUBE_TRANSDUCER.md` | LSB-first sequential carry transducer for \(3n+1\) and \(d\)-bit Hamming-metric projection onto \(Q_d\). |
| **09** | `09_CARRY_LYAPUNOV_REDUCTION.md` | Carry-weighted Lyapunov potential (5-and-2 weight calibration) and step-drift inequalities. |
| **10** | `10_INFINITE_HYPERCUBE_UNITARY_CLOSURE.md` | Graded hypercube tower, \(Q_4\) flux tesseract invariance, and residue-class glide bounds. |
| **11** | `11_AFFINE_CONGRUENCE_SHELL_CUTOFF.md` | Iterated affine identity \(2^{A_k} T^k(n) = 3^k n + C_k\), strengthened offset bound for \(k \ge 1\), and shell cutoff descent. |
| **12** | `12_THREE_BLOCK_CARRY_SYNC.md` | `TesseractCell` 3-block synchronization, automatic region (\(1 \le k \le d-1\)), `decide` base-shell closure (\(d \le 3\)), and `OpenRegionCarrySync`. |
| **13** | `13_FUEL_EXHAUSTION_SPINE_DEPLETION.md` | Stored fuel capacity \(\nu_2(n+1) \le L(n)\), \(7 \pmod 8\) spine burn, pin-exit contraction, and global descent closure. |

---

## Lean 4 Formalization Modules (`*.lean`)

All Lean modules target **Lean `v4.14.0`** with **zero external dependencies** (no `Mathlib`):

| Lean Module | Companion Papers | Formalized Definitions & Theorems |
| :--- | :--- | :--- |
| `ZeroRegimentCollatz.lean` | Papers `01`–`04` | Core `syracuse` step, `v2` valuation, binary shell width \(L(n)\), and \(\bmod 8\) rail lemmas. |
| `ZeroRegimentCylinder.lean` | Papers `05`–`06` | Multi-step 2-adic cylinder sets, valuation sums \(A_k\), and multi-cycle bit-consumption bounds. |
| `ZeroRegimentBitLock.lean` | Paper `07` | Structural bit-locking invariants and nonlinear division bounds (`Nat.div_lt_iff_lt_mul`). |
| `ZeroRegimentCarry.lean` | Paper `08` | Sequential carry transducer state transitions and carry-chain invariants for \(3n+1\). |
| `ZeroRegimentLyapunov.lean` | Paper `09` | Weighted Lyapunov potential function, numerator congruence identities, and single-block drift. |
| `ZeroRegimentHypercube.lean` | Paper `10` | Graded hypercube tower, \(Q_4\) tesseract invariants, and residue-class glide inequalities. |
| `ZeroRegimentAffineCutoff.lean` | Paper `11` | Iterated affine identity, \(2^{A_k}\) congruence lock, strengthened offset bound, and `collatz_closed_of_carrySync`. |
| `ZeroRegimentCarrySync.lean` | Paper `12` | `TesseractCell`, `automatic_region_ratio` (\(d \ge 3, 1 \le k \le d-1\)), base-shell closure (\(d \le 3\)), and `OpenRegionCarrySync`. |
| `ZeroRegimentFuelDescent.lean` | Paper `13` | `bounded_7mod8_run`, spine exhaustion into \(1\) or \(5 \pmod 8\), pin-exit contraction, and `collatz_unconditional`. |

---

## Module Dependency & Import Chain

The terminal modules form a linear import pipeline:

```text
ZeroRegimentCollatz.lean
  └── ZeroRegimentCylinder.lean
        └── ZeroRegimentBitLock.lean
              └── ZeroRegimentCarry.lean
                    └── ZeroRegimentLyapunov.lean
                          └── ZeroRegimentHypercube.lean      (Paper 10)
                                └── ZeroRegimentAffineCutoff.lean   (Paper 11)
                                      └── ZeroRegimentCarrySync.lean      (Paper 12)
                                            └── ZeroRegimentFuelDescent.lean    (Paper 13)
```

### Building & Axiom Verification

From the repository root (`zero-regiment-calculus/`):

```bash
export LEAN_PATH="\((pwd):\)(pwd)/collatz"
lean -o collatz/ZeroRegimentFuelDescent.olean collatz/ZeroRegimentFuelDescent.lean
```
