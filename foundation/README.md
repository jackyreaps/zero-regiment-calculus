# `foundation/` — Upstream Non-Peano Zero-Regiment Foundation

**Author:** James Dean (JackyReaps)  
**Verification Standard:** Pure Lean 4 (`Init`-only, zero Mathlib, zero `lakefile`, zero `sorry`, axioms `[propext, Quot.sound]`)

## Overview

Upstream, zero-free higher-dimensional foundation of **Zero-Regiment Calculus (ZRC)**:

1. **`ZeroRegimentFoundation.lean`** — defines `ZRSpace` (anchored at `unit`), `CellFace` (6 = 2·3), `CornerRay` (8 = 2³), `AngularHinge` (45°), and proves `reflect_involutive : reflect (reflect x) = x` with no `Nat` dependencies.
2. **`PeanoRefutation.lean`** — proves that any reflection-invariant projection `ZRSpace → Nat` is non-injective (`peano_projection_not_injective`) and collapses antipodal cubic-cell duals (`peano_collapses_cubic_duality`).

## CI setup

`LEAN_PATH="$(pwd):$(pwd)/foundation:$(pwd)/collatz"` — allows bare `import ZeroRegimentFoundation` throughout downstream modules.

## Build

```bash
LEAN_PATH="`\((pwd):\)`(pwd)/foundation:$(pwd)/collatz" lean foundation/ZeroRegimentFoundation.lean
LEAN_PATH="`\((pwd):\)`(pwd)/foundation:$(pwd)/collatz" lean foundation/PeanoRefutation.lean
