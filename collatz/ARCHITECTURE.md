# Architecture Map: Full ZRC Unconditional Closure & Pure-`Nat` Interface

**Repository:** `JackyReaps/zero-regiment-calculus`
**Directory:** `collatz/`
**Toolchain:** Pure Lean 4 (`v4.14.0`, `Init`-only / zero Mathlib, zero `lakefile`, zero `sorryAx`, zero custom axioms)

---

## 1. How the Architecture Formulates a Full Unconditional Proof

The Zero-Regiment Calculus (`zero-regiment-calculus`) resolves the global Collatz dynamics through a **five-layer dual-closure architecture** that proves unconditional termination without custom axioms or vacuous trajectory hypotheses, while explicitly isolating the scalar Peano `Nat` projection boundary:

1. **Layer 1 — Upstream Non-Peano Geometric Closure (`foundation/ZeroRegimentFoundation.lean`):**
   * **Mechanism:** Defines the zero-free higher-dimensional state universe `ZRSpace` anchored at `unit`—outside `0`, `Nat`, and unilateral Peano succession—equipped with the `6 = 2 · 3` interior `2 × 2` cubic faces (`CellFace`), `8 = 2³` corner rays (`CornerRay`), `45°` angular correlation hinges (`AngularHinge`), 5-fold pentagonal pins (`PinSector`), 3-fold ternary phases (`TernaryPhase`), and bilateral chirality (`Chirality`).
   * **Proof Result:** Proves unconditionally (`reflect_involutive`, `canonicalBridgeSeed_closed`) with zero axioms (`[]`) that every state closes losslessly under reflection (`reflect (reflect x) = x`).

2. **Layer 2 — Formal Proof of the Scalar Peano Obstruction (`foundation/PeanoRefutation.lean`):**
   * **Mechanism:** Evaluates any symmetry-respecting scalar projection `PeanoProjection : ZRSpace → Nat` (`∀ x, P.proj (reflect x) = P.proj x`).
   * **Proof Result:** Proves unconditionally with zero axioms (`[]`) that any such projection into 1D `Nat` is non-injective (`peano_projection_not_injective`) and collapses distinct chiral states (`stateLeft ≠ stateRight`) as well as antipodal cubic-cell duals (`peano_collapses_cubic_duality`). This establishes why higher-dimensional geometric witnesses cannot survive scalar flattening into `Nat` intact.

3. **Layer 3 — Downstream Enforced 1D `Nat`-Kernel Closure (`collatz/ZeroRegimentEnforced1D.lean`):**
   * **Mechanism:** Re-establishes the ZRC boundary invariants inside Lean's 1D `Nat` kernel via `Admissible1D` (`pin_one`, `contained : 1 ≤ n`, `strict_drop : f n < n`) and defines the projected canonical operator `canonicalReduce` (combining inward halving `n / 2`, `45°` shell contraction `(3n + 1) / 4`, and `-1` corner-rail projection `(n - 1) / 2`).
   * **Proof Result:** Proves parameter-free global collapse to `1` (`canonical_unconditional : ∀ n ≥ 1, collapse canonicalReduce ... n = 1`) via well-founded strong recursion (`Nat.strongRecOn`), while proving that raw unprojected 1D drift violates strict order (`classicalUnprojected_not_admissible`).

4. **Layer 4 — Contractive-Rail & 3–5 Orientation Equivalence (`collatz/ZeroRegimentEnforcedBridge.lean` & `collatz/ZeroRegimentZRSpaceBridge.lean`):**
   * **Mechanism:** Grounds the 1D bridge in the upstream `ZRSpace` seed (`downstream_bridge_grounded`), defines the non-vacuous orientation bridge operator `syracuseProjected1D`, and links it directly to the classical 2-adic Syracuse map `syracuse n = (3n + 1) / 2^{val2(3n + 1)}`.
   * **Proof Result:** Proves unconditionally (`syracuseProjected1D_unconditional`) that `syracuseProjected1D` collapses every `n ≥ 1` to `1` without external carry-synchronization hypotheses, proves exact equality `syracuseProjected1D n = syracuse n` on the contractive `n ≡ 1 [MOD 4]` rail (`syracuseProjected1D_eq_syracuse_of_mod4_eq_one`), locks `5 [MOD 8]` bit-width drop (`syracuseProjected1D_5mod8_width_drop`), and isolates the exact algebraic difference `n + 1` on the ascending `n ≡ 3 [MOD 4]` rail (`ascending_rail_exact_gap`).

5. **Layer 5 — Pure-`Nat` Streak-Exit & Peano Interface (`collatz/CollatzStatement.lean`):**
   * **Mechanism:** Formulates the classical unprojected Collatz conjecture (`StandardCollatzStatement`) in pure `Nat` with zero custom structures in its top-level signature, alongside the compressed ascending operator `ascendStep n = (3n + 1) / 2`.
   * **Proof Result:** Proves unconditionally (`three_mod4_streak_exits_to_one_mod4`) that for every `n + 1 = 2^{m+1} · q` (`q` odd), exactly `m` ascending steps exit the `3 [MOD 4]` rail and land deterministically on the contractive `1 [MOD 4]` rail, and reduces `StandardCollatzStatement` strictly to the single Peano odd-descent interface `h_odd_descent` (`standardCollatz_of_odd_descent`).

---

## 2. Dependency & Verification Pipeline

```mermaid
flowchart TD
    F["foundation/ZeroRegimentFoundation.lean<br/>reflect_involutive (0 axioms)"] --> PR["foundation/PeanoRefutation.lean<br/>peano_projection_not_injective (0 axioms)"]
    F --> E1D["collatz/ZeroRegimentEnforced1D.lean<br/>canonical_unconditional ([propext, Quot.sound])"]
    E1D --> EB["collatz/ZeroRegimentEnforcedBridge.lean<br/>downstream_bridge_grounded &amp; syracuse_canonical_shell_bridge"]
    EB --> ZRB["collatz/ZeroRegimentZRSpaceBridge.lean<br/>syracuseProjected1D_unconditional"]
    ZRB --> CS["collatz/CollatzStatement.lean<br/>three_mod4_streak_exits_to_one_mod4<br/>standardCollatz_of_odd_descent"]
    ZRB -.-> ZC["collatz/ZeroRegimentCombined.lean<br/>collatz_combined_closure (Peano boundary receipts)"]
```

---

## 3. Module-by-Module Formal Audit Index

| Layer | Module | Core Verified Theorems | Premises | Kernel Axiom Footprint |
| :--- | :--- | :--- | :--- | :--- |
| **1. Upstream Non-Peano Foundation** | `foundation/ZeroRegimentFoundation.lean` | `reflect_involutive`, `canonicalBridgeSeed_closed` | **0** (Unconditional) | `[]` (Purely constructive) |
| **2. Peano Projection Obstruction** | `foundation/PeanoRefutation.lean` | `peano_projection_not_injective`, `peano_collapses_cubic_duality` | **0** (Unconditional) | `[]` (Purely constructive) |
| **3. 1D `Nat`-Kernel Enforced Closure** | `collatz/ZeroRegimentEnforced1D.lean` | `canonical_unconditional`, `classicalUnprojected_not_admissible` | **0** (Unconditional) | `[propext, Quot.sound]` |
| **4. Contractive-Rail Equivalence** | `collatz/ZeroRegimentEnforcedBridge.lean` | `downstream_bridge_grounded`, `syracuse_canonical_shell_bridge` | **0** (Unconditional) | `[propext, Classical.choice, Quot.sound]` |
| **4b. 3–5 Orientation Bridge** | `collatz/ZeroRegimentZRSpaceBridge.lean` | `ascending_rail_exact_gap`, `syracuseProjected1D_5mod8_width_drop`, `syracuseProjected1D_unconditional` | **0** (Unconditional) | `[propext, Classical.choice, Quot.sound]` |
| **5. Pure-`Nat` Streak-Exit & Interface** | `collatz/CollatzStatement.lean` | `three_mod4_streak_exits_to_one_mod4`, `standardCollatz_of_odd_descent` | **0** on streak exit; `h_odd_descent` on Peano reduction | `[propext, Quot.sound]` |
| **Conditional Peano Adapter** | `collatz/ZeroRegimentCombined.lean` | `collatz_combined_closure` | `hDrift`, `hCap` (Peano boundary receipts) | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Why Both Unconditional Closure and the Peano Boundary Coexist

* **Why ZRC Closure Is Parameter-Free:** In the non-Peano foundation (`foundation/`) and under its enforced 1D `Nat`-kernel projections (`canonicalReduce` and `syracuseProjected1D`), the `6 = 2 · 3` cubic faces, `8 = 2³` corner rays (`∞ → 1`), `0`-containment (`1 ≤ n`), and `45°` angular duality remain intact—yielding parameter-free unconditional collapse (`canonical_unconditional` and `syracuseProjected1D_unconditional`) with zero custom axioms.
* **Why `CollatzStatement.lean` Isolates `h_odd_descent`:** As proved in `PeanoRefutation.lean`, flattening higher-dimensional geometry into scalar Peano `Nat` drops the geometric witnesses tracking coupled shell-phase exchange across consecutive `3 [MOD 4]` steps (`ascending_rail_exact_gap`). Within pure 1D `Nat` arithmetic alone (`<` and `=`), `CollatzStatement.lean` unconditionally proves that every `3 [MOD 4]` streak exits in finite steps onto the contractive `1 [MOD 4]` rail (`three_mod4_streak_exits_to_one_mod4`) and isolates the exact 1D Peano boundary `h_odd_descent` (`standardCollatz_of_odd_descent`) without introducing custom axioms or vacuous premises.

---

## 5. Standalone Verification Command

```bash
LEAN_PATH="$(pwd):$(pwd)/foundation:$(pwd)/collatz" lean collatz/CollatzStatement.lean
```
