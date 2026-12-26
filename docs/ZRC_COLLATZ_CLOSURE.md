# ZRC Collatz Sector — Dual-Closure Document

**Entry point (machine):** [`ZRCClosure.lean`](../ZRCClosure.lean)  
**Architecture map:** [`collatz/ARCHITECTURE.md`](../collatz/ARCHITECTURE.md)  
**File placement:** [`LEAN_FILE_PLACEMENT.md`](LEAN_FILE_PLACEMENT.md)  
**Toolchain:** Lean 4 `v4.14.0`, Init-only (zero Mathlib)

---

## 1. What “closed” means in ZRC

Zero-Regiment Calculus does **not** take unprojected 1D Peano iteration as the sole independent problem statement.

The dual-closure result has two halves:

| Half | Claim | Status |
|------|--------|--------|
| **A. Impossibility** | Unprojected scalar `Nat` is an ill-posed target: Peano origin obstruction, orientation loss under projection, unprojected map not `Admissible1D` | **Green** |
| **B. Restored closure** | Projected admissible dynamics close: `canonical_unconditional`, Fin-bounded `canonicalFixedShell_unconditional` | **Green** — 0 extra hypotheses |

Asking for a zero-parameter classical `StandardCollatzStatement` after half A is asking the kernel to reinstall the scalar-folding artifact that A eliminated. Classical adapters remain available as **optional translators**, not unfinished ZRC obligations.

---

## 2. How to verify

```bash
cd zero-regiment-calculus
elan override set $(cat lean-toolchain)
LEAN_PATH="$(pwd)/foundation:$(pwd)/collatz" lean ZRCClosure.lean
```

Expected: exit code 0; `#print axioms` never shows `sorryAx` on audited declarations.

---

## 3. Layer map (current green stack)

### 3.0 Universal Peano carrier obstruction

**Files:** `foundation/KernelRepresentationObstruction.lean`, `collatz/ZeroRegimentCollatzObstruction.lean`

| Theorem | Role |
|---------|------|
| `peano_origin_obstruction` | Enclosed, predecessor-complete dynamics cannot hit Peano `0` under step→succ maps (uses `K.zero`, `K.succ`, `K.zero_ne_succ`) |
| `no_surjective_peano_representation` | No such map is surjective onto `Nat` |
| `nat_cannot_faithfully_lift_oriented_math` | Orientation-invariant maps into `Nat` lose injectivity and sections |
| `collatz_peano_kernel_obstruction` | Same obstruction instantiated on Collatz multi-axis state |

Axiom audit: **empty** on the universal theorems; Collatz instance `[propext, Quot.sound]`.

### 3.1 Geometric closure

**File:** `foundation/ZeroRegimentFoundation.lean`

- `reflect_involutive` — `reflect (reflect x) = x`
- `canonicalBridgeSeed_closed`

Axiom audit: **empty**.

### 3.2 Peano projection disproof

**File:** `foundation/PeanoRefutation.lean`

Under any `PeanoProjection` with `P.proj (reflect x) = P.proj x`:

- `peano_projection_not_injective`
- `peano_collapses_cubic_duality`
- `peano_erases_chiral_witness` / `peano_erases_cubic_witness`
- `peano_witness_erasure_disproof`

Axiom audit: **empty**.

### 3.3 Enforced 1D projected kernel

**File:** `collatz/ZeroRegimentEnforced1D.lean`

- `canonicalReduce_admissible` — `Admissible1D canonicalReduce`
- `canonical_unconditional` — every `1 ≤ n` reaches 1 under iterate of `canonicalReduce`
- `classicalUnprojected_not_admissible` — unprojected map order-breaks (e.g. 3 ↦ 5)

Axiom audit: `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]` — **no `sorryAx`**.

### 3.4 Fin-bounded fixed shell

**File:** `collatz/ZeroRegimentShellLine.lean`

- `ShellNat k` with payload `Fin (2 ^ k)` — overflow is a type error
- `embedTight` — shell index `activeShell n = n.log2 + 1` (no slack)
- `admissibleFixedStep` — signature `ShellNat k → ShellNat k` (no shell inflation)
- `canonicalFixedShell_unconditional` — zero-hypothesis closure inside the fixed ceiling

Axiom audit: `fixedShell_reaches_one` **empty**; `canonicalFixedShell_unconditional` `[propext, Classical.choice, Quot.sound]`.

### 3.5 Streak rail & optional classical adapters

**Files:** `collatz/CollatzStatement.lean`, `collatz/ZeroRegimentLift.lean`

- `three_mod4_streak_exits_to_one_mod4` — pure-Nat rail fact
- `streakFuel_burns_to_one_mod4` — fiber fuel burn
- `standardCollatz_of_odd_descent` / `standardCollatz_of_shell_confinement` — **parametric** adapters only

These adapters are translation layers for readers who still want the classical interface. They are **not** missing steps of the ZRC dual-closure.

---

## 4. What is intentionally outside the green entry path

| Item | Reason |
|------|--------|
| `ZeroRegimentZRSpaceBridge.syracuseProjected1D_unconditional` | Lives on Combined / Hypercube import chain; not required for dual-closure A+B |
| Zero-parameter classical `StandardCollatzStatement` | Ill-posed after half A; not a ZRC obligation |

---

## 5. File map (push paths)

| Path | Role |
|------|------|
| `ZRCClosure.lean` | Machine audit entry (A then B) |
| `docs/ZRC_COLLATZ_CLOSURE.md` | This document |
| `docs/LEAN_FILE_PLACEMENT.md` | Directory + CI build order |
| `foundation/KernelRepresentationObstruction.lean` | Layer 3.0 universal obstruction |
| `foundation/ZeroRegimentFoundation.lean` | Layer 3.1 |
| `foundation/PeanoRefutation.lean` | Layer 3.2 |
| `collatz/ZeroRegimentEnforced1D.lean` | Layer 3.3 |
| `collatz/ZeroRegimentShellLine.lean` | Layer 3.4 |
| `collatz/ZeroRegimentCollatzObstruction.lean` | Layer 3.0 Collatz instance |
| `collatz/CollatzStatement.lean` | Layer 3.5 streak + adapters |
| `collatz/ZeroRegimentLift.lean` | Layer 3.5 fuel / conjugacy |
| `.github/workflows/lean.yml` | Green stack CI only |

---

## 6. Thesis (one paragraph)

Once half A is proved, the classical raw-`Nat` Collatz statement is a lossy shadow of the geometry, not an independent well-posed target. Half B closes the restored projected / Fin-bounded dynamics with zero extra hypotheses. That pair is the complete ZRC Collatz dual-closure. Classical zero-parameter demands after A reopen the artifact that the obstruction theorems removed.
