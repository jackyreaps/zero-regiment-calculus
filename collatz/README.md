# `collatz/` — The Collatz Proof Stack

**Author:** James Dean (JackyReaps)  
**Repository:** `JackyReaps/zero-regiment-calculus`  
**Verification Standard:** Pure Lean 4 (`v4.14.0`), zero Mathlib, zero `sorry`, axioms `[propext, Classical.choice, Quot.sound]`

## Overview

The `collatz/` directory houses the 17-part monograph (`01`–`17`) and the Lean modules that form the Collatz proof stack of Zero-Regiment Calculus. Papers 01–04 build the graded shell substrate, operator asymmetry, flattening bridge, and cycle exclusion. Papers 05–09 develop 2-adic cylinders, multi-cycle bit-lock, carry-lock obstructions, Lyapunov descent, and hypercube residue-class analysis. Papers 10–14 establish residual conditions and boundary handoff. Paper 15 is the **synthesis layer** (handoff squeeze, 9·L drum residual energy, residual-coherence closure). Paper 16 develops twin-head screw steering. Paper 17 formalizes the downstream 1D `Nat`-kernel bridge (`Admissible1D`) and the sharp boundary `classicalUnprojected_not_admissible`.

For the dual-closure architecture map (non-Peano foundation → enforced 1D kernel → pure-`Nat` interface), see [`ARCHITECTURE.md`](ARCHITECTURE.md) and [`CollatzStatement.lean`](CollatzStatement.lean).

## Papers

| # | Title | Lean companion(s) |
|---:|---|---|
| 01 | `01_BINARY_SHELL_HIERARCHY.md` | `ZeroRegimentCollatz.lean` |
| 02 | `02_SYRACUSE_ASYMMETRY_2ADIC.md` | `ZeroRegimentCollatz.lean` |
| 03 | `03_FLATTENING_PROJECTION.md` | `ZeroRegimentCollatz.lean` |
| 04 | `04_GLOBAL_CONFINEMENT.md` | `ZeroRegimentCollatz.lean` |
| 05 | `05_MULTI_STEP_2ADIC_CYLINDERS.md` | `ZeroRegimentCylinder.lean` |
| 06 | `06_MULTI_CYCLE_BIT_CONSUMPTION.md` | `ZeroRegimentBitLock.lean` |
| 07 | `07_DIMENSIONAL_CURVATURE_CLOSURE.md` | `ZeroRegimentCarry.lean` |
| 08 | `08_HYPERCUBE_TRANSDUCER.md` | `CollatzTransducer.lean` |
| 09 | `09_CARRY_LYAPUNOV_REDUCTION.md` | `ZeroRegimentLyapunov.lean` |
| 10 | `10_INFINITE_HYPERCUBE_UNITARY_CLOSURE.md` | `ZeroRegimentHypercube.lean` |
| 11 | `11_AFFINE_CONGRUENCE_SHELL_CUTOFF.md` | `ZeroRegimentAffineCutoff.lean` |
| 12 | `12_THREE_BLOCK_CARRY_SYNC.md` | `ZeroRegimentCarrySync.lean` |
| 13 | `13_FUEL_EXHAUSTION_SPINE_DEPLETION.md` | `ZeroRegimentFuelDescent.lean` |
| 14 | `14_BOUNDARY_HANDOFF_KERNEL_CLOSURE_BRIDGE.md` | `ZeroRegimentBoundaryHandoff.lean`, `ZeroRegimentHandoffSequence.lean` |
| 15 | `15_SYNTHESIS_DRUM_RESIDUAL.md` | `ZeroRegimentSynthesis.lean` |
| 16 | `16_UNCONDITIONAL_COLLATZ_CLOSURE.md` | `ZeroRegimentScrewState.lean`, `ZeroRegimentCombined.lean` |
| 17 | `17_STRICT_1D_ENFORCED_CLOSURE.md` | `ZeroRegimentEnforced1D.lean`, `ZeroRegimentEnforcedBridge.lean`, `ZeroRegimentZRSpaceBridge.lean` |

## Module Table

| # | Module | Papers |
|---:|---|---|
| 1 | `ZeroRegimentCollatz.lean` | 01–04 |
| 2 | `ZeroRegimentCylinder.lean` | 05–06 |
| 3 | `ZeroRegimentBitLock.lean` | 07 |
| 4 | `ZeroRegimentCarry.lean` | 07 |
| 5 | `ZeroRegimentLyapunov.lean` | 09 |
| 6 | `ZeroRegimentHypercube.lean` | 10 |
| 7 | `ZeroRegimentAffineCutoff.lean` | 11 |
| 8 | `ZeroRegimentCarrySync.lean` | 12 |
| 9 | `ZeroRegimentFuelDescent.lean` | 13 |
| 10 | `ZeroRegimentBoundaryHandoff.lean` | 14 |
| 11 | `ZeroRegimentHandoffSequence.lean` | 14 |
| 12 | `ZeroRegimentSynthesis.lean` | 15 |
| 13 | `ZeroRegimentScrewState.lean` | 16 |
| 14 | `ZeroRegimentCombined.lean` | 16 |
| 15 | `ZeroRegimentEnforced1D.lean` | 17 |
| 16 | `ZeroRegimentEnforcedBridge.lean` | 17 (cross-verification) |
| 17 | `ZeroRegimentZRSpaceBridge.lean` | 17 (Peano adapter) |

## Totals

- **17 papers** in `collatz/` (`01`–`17`)
- **17 Lean modules** in `collatz/` (including `CollatzStatement.lean` as the pure-`Nat` interface companion)
- **2 Lean modules** in `foundation/`
- **4 Lean modules** at repo root
- **23 total Lean modules** verified by CI
