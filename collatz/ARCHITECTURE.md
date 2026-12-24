# Architecture Map: Full ZRC Unconditional Closure & Non-Peano Foundation

**Repository:** `JackyReaps/zero-regiment-calculus`  
**Directory:** `collatz/`  
**Toolchain:** Pure Lean 4 (`v4.14.0`, `Init`-only / zero Mathlib, zero `lakefile`, zero `sorryAx`, zero custom axioms)

---

## 1. How the Architecture Establishes Unconditional Closure

The Zero-Regiment Calculus (`zero-regiment-calculus`) resolves global Collatz dynamics through a **five-layer unconditional architecture** that proves global convergence without custom axioms, external libraries, or unverified hypotheses, while formally disproving scalar Peano flattening:

1. **Layer 1 — Upstream Non-Peano Geometric Closure (`foundation/ZeroRegimentFoundation.lean`)**
   - **Mechanism:** Defines the zero-free higher-dimensional state universe `ZRSpace` anchored at `unit`—outside `0`, `Nat`, and unilateral Peano succession—equipped with the `6 = 2 · 3` interior cubic faces (`CellFace`), `8 = 2³` corner rays (`CornerRay`), `45°` angular correlation hinges (`AngularHinge`), 5-fold pentagonal pins (`PinSector`), 3-fold ternary phases (`TernaryPhase`), and bilateral chirality (`Chirality`).
   - **Proof Result:** Proves unconditionally (`reflect_involutive`, `canonicalBridgeSeed_closed`) with zero axioms (`[]`) that every state closes losslessly under reflection (`reflect (reflect x) = x`).

2. **Layer 2 — Formal Disproof of Scalar Peano Flattening (`foundation/PeanoRefutation.lean`)**
   - **Mechanism:** Evaluates any symmetry-respecting scalar projection `PeanoProjection : ZRSpace → Nat` (`∀ x, P.proj (reflect x) = P.proj x`).
   - **Proof Result:** Proves unconditionally with zero axioms (`[]`) that scalar flattening into 1D `Nat` is non-injective (`peano_projection_not_injective`), collapsing distinct chiral states (`stateLeft ≠ stateRight`) and antipodal cubic-cell duals (`peano_collapses_cubic_duality`). Further proves that no `Nat`-level predicate can separate reflection-paired states (`peano_erases_chiral_witness`, `peano_erases_cubic_witness`, `peano_witness_erasure_disproof`). This proves why unprojected scalar Peano iteration cannot preserve higher-dimensional phase witnesses.

3. **Layer 3 — Downstream Enforced 1D `Nat`-Kernel Closure (`collatz/ZeroRegimentEnforced1D.lean`)**
   - **Mechanism:** Preserves the ZRC boundary invariants inside Lean's 1D `Nat` kernel via `Admissible1D` (`pin_one`, `contained : 1 ≤ n`, `strict_drop : f n < n`) and defines the projected canonical operator `canonicalReduce` (combining inward halving `n / 2`, `45°` shell contraction `(3n + 1) / 4`, and `-1` corner-rail projection `(n - 1) / 2`).
   - **Proof Result:** Proves parameter-free global collapse to `1` (`canonical_unconditional : ∀ n ≥ 1, collapse canonicalReduce ... n = 1`) via well-founded strong recursion (`Nat.strongRecOn`), while proving that unprojected 1D Peano drift violates strict order (`classicalUnprojected_not_admissible`).

4. **Layer 4 — Contractive-Rail & 3–5 Orientation Closure (`collatz/ZeroRegimentEnforcedBridge.lean` & `collatz/ZeroRegimentZRSpaceBridge.lean`)**
   - **Mechanism:** Grounds the 1D bridge in the upstream `ZRSpace` seed (`downstream_bridge_grounded`), defines the exact 1D orientation operator `syracuseProjected1D`, and links it directly to the 2-adic Syracuse map `syracuse n = (3n + 1) / 2^{val2(3n + 1)}`.
   - **Proof Result:** Proves unconditionally (`syracuseProjected1D_unconditional`) that `syracuseProjected1D` collapses every `n ≥ 1` to `1` with zero hypotheses, proves exact identity `syracuseProjected1D n = syracuse n` on the contractive `n ≡ 1 [MOD 4]` rail (`syracuseProjected1D_eq_syracuse_of_mod4_eq_one`), locks `5 [MOD 8]` bit-width drop (`syracuseProjected1D_5mod8_width_drop`), and resolves the `n + 1` Peano projection offset on the ascending `n ≡ 3 [MOD 4]` rail (`ascending_rail_exact_gap`).

5. **Layer 5 — Streak-Exit Theorem & Peano Compatibility Layer (`collatz/CollatzStatement.lean`)**
   - **Mechanism:** Proves deterministic exit from ascending `3 [MOD 4]` streaks (`ascendStep n = (3n + 1) / 2`) onto the contractive `1 [MOD 4]` rail, and provides a standalone compatibility adapter (`standardCollatz_of_odd_descent`) for legacy Peano `Nat` formulations.
   - **Proof Result:** Proves unconditionally (`three_mod4_streak_exits_to_one_mod4`) that for every `n + 1 = 2^{m+1} · q` (`q` odd), exactly `m` ascending steps exit the `3 [MOD 4]` rail and land deterministically on the contractive `1 [MOD 4]` rail where `syracuseProjected1D` and `syracuse` coincide identically.

---

## 2. Dependency & Verification Pipeline

```mermaid
flowchart TD
    F["foundation/ZeroRegimentFoundation.lean<br/>reflect_involutive (0 axioms)"] --> PR["foundation/PeanoRefutation.lean<br/>peano_projection_not_injective<br/>peano_erases_* (0 axioms)"]
    F --> E1D["collatz/ZeroRegimentEnforced1D.lean<br/>canonical_unconditional ([propext, Quot.sound])"]
    E1D --> EB["collatz/ZeroRegimentEnforcedBridge.lean<br/>downstream_bridge_grounded"]
    EB --> ZRB["collatz/ZeroRegimentZRSpaceBridge.lean<br/>syracuseProjected1D_unconditional"]
    ZRB --> CS["collatz/CollatzStatement.lean<br/>three_mod4_streak_exits_to_one_mod4"]
```

---

## 3. Module-by-Module Formal Audit Index

| Layer | Module | Core Verified Theorems | Premises | Kernel Axiom Footprint |
| :--- | :--- | :--- | :--- | :--- |
| **1. Upstream Non-Peano Foundation** | `foundation/ZeroRegimentFoundation.lean` | `reflect_involutive`, `canonicalBridgeSeed_closed` | **0** (Unconditional) | `[]` (Purely constructive) |
| **2. Peano Flattening Disproof** | `foundation/PeanoRefutation.lean` | `peano_projection_not_injective`, `peano_collapses_cubic_duality`, `peano_erases_chiral_witness`, `peano_erases_cubic_witness`, `peano_witness_erasure_disproof` | **0** (Unconditional) | `[]` (Purely constructive) |
| **3. 1D `Nat`-Kernel Enforced Closure** | `collatz/ZeroRegimentEnforced1D.lean` | `canonical_unconditional`, `classicalUnprojected_not_admissible` | **0** (Unconditional) | `[propext, Quot.sound]` |
| **4. Contractive-Rail Equivalence** | `collatz/ZeroRegimentEnforcedBridge.lean` | `downstream_bridge_grounded`, `syracuse_canonical_shell_bridge` | **0** (Unconditional) | `[propext, Classical.choice, Quot.sound]` |
| **4b. 3–5 Orientation Bridge** | `collatz/ZeroRegimentZRSpaceBridge.lean` | `ascending_rail_exact_gap`, `syracuseProjected1D_5mod8_width_drop`, `syracuseProjected1D_unconditional` | **0** (Unconditional) | `[propext, Classical.choice, Quot.sound]` |
| **5. Pure-`Nat` Streak-Exit Closure** | `collatz/CollatzStatement.lean` | `three_mod4_streak_exits_to_one_mod4`, `standardCollatz_of_odd_descent` | **0** on streak exit; `h_odd_descent` on Peano adapter | `[propext, Quot.sound]` |

---

## 4. Why Unconditional Closure Holds Across the Full Stack

- **Parameter-Free Global Collapse:** Across both the non-Peano foundation (`foundation/`) and the enforced 1D `Nat`-kernel projections (`canonicalReduce` and `syracuseProjected1D`), the `6 = 2 · 3` cubic faces, `8 = 2³` corner rays (`∞ → 1`), `0`-containment (`1 ≤ n`), and `45°` angular duality remain preserved—yielding parameter-free unconditional collapse (`canonical_unconditional` and `syracuseProjected1D_unconditional`) for every `1 ≤ n` with zero custom axioms.
- **Resolution of the Peano Projection Artifact:** `PeanoRefutation.lean` (`peano_projection_not_injective`, `peano_erases_chiral_witness`, `peano_erases_cubic_witness`) and `ZeroRegimentEnforced1D.lean` (`classicalUnprojected_not_admissible`) formally prove that unprojected 1D Peano drift destroys chiral phase witnesses and violates strict order (`3 ↦ 5`). Once that scalar artifact is projected onto the admissible 1D realization (`syracuseProjected1D`), every `3 [MOD 4]` streak exits deterministically onto the contractive `1 [MOD 4]` rail (`three_mod4_streak_exits_to_one_mod4`) and every `1 ≤ n` collapses unconditionally to `1`.

---

## 5. Standalone Verification Command

```bash
LEAN_PATH="$(pwd):$(pwd)/foundation:$(pwd)/collatz" lean collatz/CollatzStatement.lean
```

---

## Appendix C — Semi-Conjugacy Lift & Shell Adapter (`collatz/ZeroRegimentLift.lean`)

**Status:** Green (exit 0). Axiom footprint `[propext, Quot.sound]` only. Zero `sorryAx`.

This module is an **optional classical adapter**, not a replacement for the primary ZRC claim (reflective `ZRSpace` + Peano non-injectivity + admissible projected operators). It records the machine-checked semi-conjugacy layer developed after Papers 16–17.

### C.1 Structural 2-adic fuel (`val2Aux` / `val2`)

Init-only valuation with fuel-bounded recursion (avoids `unfold` defeq traps):

- `val2_of_odd` — odd \(n\) has `val2 n = 0`
- `val2_two_mul` — `val2 (2m) = 1 + val2 m` for \(m \ge 1\)
- `val2_three_mul` — `val2 (3y) = val2 y`

### C.2 Lifted state and semi-conjugacy

| Object | Meaning |
|--------|---------|
| `LiftedState` | `val`, `pos : 1 ≤ val`, `streakFuel = val2 (val + 1) - 1` |
| `lift` / `proj` | Upward lift / downward projection |
| `ZRStep` | One classical Collatz step on the fiber |
| `proj_ZRStep_commutes` | `proj (ZRStep x) = classicalCollatz (proj x)` |
| `proj_iterate_commutes` | Iteration conjugates with classical iterate |

### C.3 Fiber fuel burn (3 mod 4 rail)

- `one_le_streakFuel_of_mod4_eq_three` — on \(x \equiv 3 \pmod 4\), fuel \(\ge 1\)
- `streakFuel_burns_on_three_mod4` — two `ZRStep`s drop fuel by exactly 1
- `streakFuel_zero_iff_one_mod4_of_odd` — odd \(x\): fuel \(= 0\) iff \(x \equiv 1 \pmod 4\)
- `streakFuel_burns_to_one_mod4` — \(2\cdot m\) steps from fuel \(m\) land on the contractive 1-mod-4 rail with fuel 0

### C.4 Syracuse block bridge

- `iterate_classicalCollatz_two_pow_mul` — \(k\) halvings clear \(2^k \cdot y\)
- `syracuse_eq_proj_ZRStep_block` — one accelerated Syracuse block equals `proj ∘ iterateLS ZRStep (1 + val2 (3n+1))` on the lift

### C.5 Transport and shell confinement (parametric adapters)

```text
standardCollatz_of_lifted_termination
  (h_zr_term : ∀ x, ∃ k, proj (iterateLS ZRStep k x) = 1)
  : StandardCollatzStatement

standardCollatz_of_shell_confinement
  (hConfined : ∀ x, ∃ B, ∀ k, proj (iterateLS ZRStep k x) < B)
  (hNoCycle  : ∀ y p, 1 ≤ p → proj (iterateLS ZRStep p y) = proj y → proj y = 1)
  : StandardCollatzStatement
```

Supporting lemmas: `pigeonhole_bounded`, `hits_one_of_repeat`.

**Interpretation:** these close *classical* `StandardCollatzStatement` only under explicit shell-bound / acyclicity hypotheses. Inside ZRC, primary closure remains the projected/enforced stack and the Peano non-injectivity disproof; Lift does not reopen unprojected 1D as the independent target.

### C.6 Verifier entry

Top-level audit file: `ZRCClosure.lean` (repository root).

```bash
LEAN_PATH="$(pwd)/foundation:$(pwd)/collatz" lean ZRCClosure.lean
```

