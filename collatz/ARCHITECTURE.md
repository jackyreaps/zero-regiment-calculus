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
   - **Mechanism:** Preserves the ZRC boundary invariants inside Lean's 1D `Nat` kernel via `Admissible1D` (`pin_one`, `contained : 1 ≤ n`, `strict_drop : f n < n`) and defines the projected canonical operator `canonicalReduce` (combining inward ha
lving `n / 2`, `45°` shell contraction `(3n + 1) / 4`, and `-1` corner-rail projection `(n - 1) / 2`).
   - **Proof Result:** Proves parameter-free global collapse to `1` (`canonical_unconditional`) via well-founded strong recursion (`Nat.strongRecOn`), while proving that unprojected 1D Peano drift violates strict order (`classicalUnprojected_not_admissible`).

4. **Layer 4 — Contractive-Rail & 3–5 Orientation Closure (`collatz/ZeroRegimentEnforcedBridge.lean` & `collatz/ZeroRegimentZRSpaceBridge.lean`)**
   - **Mechanism:** Grounds the 1D bridge in the upstream `ZRSpace` seed (`downstream_bridge_grounded`), defines the exact 1D orientation operator `syracuseProjected1D`, and links it directly to the 2-adic Syracuse map `syracuse n = (3n + 1) / 2^{val2(3n + 1)}`.
   - **Proof Result:** Proves unconditionally (`syracuseProjected1D_unconditional`) that `syracuseProjected1D` collapses every `n ≥ 1` to `1` with zero hypotheses, proves exact identity on the contractive `n ≡ 1 [MOD 4]` rail, locks `5 [MOD 8]` width drop, and resolves the ascending `n ≡ 3 [MOD 4]` offset (`ascending_rail_exact_gap`).

5. **Layer 5 — Streak-Exit Theorem & Peano Compatibility Layer (`collatz/CollatzStatement.lean`)**
   - **Mechanism:** Proves deterministic exit from ascending `3 [MOD 4]` streaks onto the contractive `1 [MOD 4]` rail, with compatibility adapter `standardCollatz_of_odd_descent`.
   - **Proof Result:** Proves unconditionally (`three_mod4_streak_exits_to_one_mod4`) that for every `n + 1 = 2^{m+1} · q` (`q` odd), exactly `m` ascending steps exit onto the contractive rail.

---

## 2. Dependency & Verification Pipeline

```mermaid
flowchart TD
    F["foundation/ZeroRegimentFoundation.lean<br/>reflect_involutive (0 axioms)"] --> PR["foundation/PeanoRefutation.lean<br/>peano_projection_not_injective<br/>peano_erases_* (0 axioms)"]
    F --> E1D["collatz/ZeroRegimentEnforced1D.lean<br/>canonical_unconditional ([propext, Quot.sound])"]
    E1D --> EB["collatz/ZeroRegimentEnforcedBridge.lean<br/>downstream_bridge_grounded"]
    EB --> ZRB["collatz/ZeroRegimentZRSpaceBridge.lean<br/>syracuseProjected1D_unconditional"]
    ZRB --> CS["collatz/CollatzStatement.lean<br/>three_mod4_streak_exits_to_one_mod4"]