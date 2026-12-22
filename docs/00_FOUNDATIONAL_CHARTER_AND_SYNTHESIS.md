# 00 — Foundational Charter & Architectural Synthesis of Zero-Regiment Calculus (ZRC)

**Author:** James Dean (JackyReaps)  
**Repository Layer:** Upper-Layer Foundational Documentation (`docs/00` — Master Entry Point above `01`–`04`)  
**Verification Standard:** Zero-Dependency Lean 4 (`v4.14.0`, `Init`-only, zero Mathlib, zero `lakefile`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]`)

---

## 1. Executive Position

**Zero-Regiment Calculus (ZRC)** establishes a zero-free, scale-regimented, higher-dimensional mathematical foundation that eliminates the structural pathologies of Peano arithmetic (`Nat`) while providing an enforced 1D `Nat`-kernel projection (`Admissible1D`).

Rather than building mathematics on an ungrounded zero primitive (`0`) and unilateral unit-step counting (`+1` toward `∞`), ZRC treats **unit identity (`1` / `ZRSpace.unit`)**, **proportional multiplicative shells ($\mathcal{S}_k$)**, and **lossless involutive reflection ($\tau^2 = \mathrm{id}$ / $J_k^2 = \mathrm{id}$)** as primary foundational ground. Within this architecture, advanced algebraic and geometric structures—including the **Upgraded Hierarchical Jacobian ($\mathfrak{J}_k^{(1)}$)**, **Second-Order Super Jacobian ($\mathfrak{J}_k^{(2)}$)**, **ZRC-Upgraded Möbius Compactification ($\mathcal{M}_k$)**, **LASL Anchor Factorization & Ceiling Filter ($G = E_\psi \circ T$, $\mathcal{L}_{\text{LASL}}$)**, **45-Cell Screw Algebra ($\mathcal{S}_{\text{screw}}$)**, and **DAG Shell Transitions**—operate as primary computational instruments across higher dimensions, while `syracuseProjected1D` and `canonicalReduce` serve as the enforced 1D `Nat`-kernel projections.

---

## 2. The Four Foundational Principles of ZRC

### Principle I — Zero-Free Substrate & Active Boundary Operator ($\partial_0$)
* **Peano Pathology:** Peano arithmetic places `0` (`Nat.zero`) inside the object domain alongside positive magnitudes, creating multiplicative annihilation ($0 \cdot x = 0$), division-by-zero singularities, and an unclosed half-line $[0, \infty)$.
* **ZRC Axiom:** Every substrate shell expels `0` (`1 ≤ n`). Zero is elevated from a static element to an **active boundary dilation operator** $\partial_0(x, k) = (b x, k + 1)$ governed by strictly positive ceiling differentials $\Delta S_k = S_k - S_{k-1} \ge 1$ and shell reflection $J_k(x) = \frac{S_0^2 b^{2k-1}}{x}$ on $\mathcal{S}_k = (S_0 b^{k-1}, S_0 b^k]$ with boundary $\partial_0 \mathcal{S}_k = \{S_0 b^{k-1}, S_0 b^k\}$.
* **Formal Realization:** `foundation/ZeroRegimentFoundation.lean` (`ZRSpace.unit` as the irreducible ground anchor) and `collatz/ZeroRegimentZRSpaceBridge.lean` (`Contained n ↔ 1 ≤ n`).

### Principle II — Proportional Scale Shells vs. Flat `+1` Succession
* **Peano Pathology:** Uniform `+1` succession (`Nat.succ`) treats unit increments at $n = 1$ (a 100% scale jump) identically to increments at $n = 10^{100}$ (a $10^{-100}$ perturbation), destroying scale invariance and forcing non-effective exponential tower bounds.
* **ZRC Axiom:** Arithmetic is stratified into nested multiplicative shells $\mathcal{S}_k = [1, S_0 b^k]$ (and binary shells $[2^{d-1}, 2^d)$). Inside shell $d$, additive unit offsets (`+1`) are not fixed constants; they are **scale-diminishing perturbations** bounded by $2^{-(d-1)}$ that contract naturally once dyadic drainage exceeds triadic scaling.
* **Formal Realization:** `collatz/ZeroRegimentEnforced1D.lean` (`prop_shell_contraction_div4`) and `collatz/ZeroRegimentCombined.lean` (`exp_surplus_of_linear_valuation`).

### Principle III — Irreducible Higher-Dimensional Geometry vs. Lossy 1D Projection
* **Peano Pathology:** Projecting coupled multi-dimensional state variables (`6 = 2 · 3` interior faces, `8 = 2³` corner rays, `45°` angular hinge, phase, torsion, chirality) onto a single scalar `Nat` axis compresses distinct geometric states onto identical integer values, breaking reversibility and manufacturing artificial upward drift.
* **ZRC Axiom:** Multi-dimensional coupled generators are primary. Dynamics evolve inside a closed, reversible state space (`ZRSpace`) equipped with an exact involutive reflection $\tau : \mathcal{X} \to \mathcal{X}$ satisfying $\tau(\tau(x)) = x$. Any symmetry-preserving scalar projection $\pi : \mathcal{X} \to \mathbb{N}$ is provably non-injective (`¬ Function.Injective π`), establishing that flat `Nat` is a lossy downstream projection rather than the primary domain.
* **Formal Realization:** `foundation/ZeroRegimentFoundation.lean` (`reflect_involutive`) and `foundation/PeanoRefutation.lean` (`peano_projection_not_injective`, `peano_collapses_cubic_duality`).

### Principle IV — Enforced 1D Projection Discipline (`Admissible1D`) & Pure-`Nat` Streak Exit
* **Peano Pathology:** Allowing uncoupled expansion steps inside a flat 1D `Nat` kernel (`classicalUnprojected` computing `(3n + 1) / 2` on $n \equiv 3 \pmod 4$) violates `Nat`'s own strict predecessor order (`n < classicalUnprojected n`, proved in `classicalUnprojected_not_admissible`).
* **ZRC Axiom:** Projecting the closed higher-dimensional geometry into a self-contained 1D `Nat` kernel enforces the three closure rules of `Admissible1D`:
  1. **Unit Pin (`pin_one`):** $f(1) = 1$.
  2. **Zero Containment (`contained`):** $\forall n \in \mathbb{N},\; 1 \le n \implies 1 \le f(n)$.
  3. **Strict Predecessor Descent (`strict_drop`):** $\forall n \in \mathbb{N},\; 1 < n \implies f(n) < n$.
  Under these rules, `syracuseProjected1D` matches `syracuse` identically across $n \equiv 1 \pmod 4$ (including $n \equiv 5 \pmod 8$ width drops) while absorbing the exact $n + 1$ ascending gap `(3n + 1)/2 - (n - 1)/2 = n + 1` onto `(n - 1) / 2` on $n \equiv 3 \pmod 4$, yielding parameter-free unconditional collapse (`syracuseProjected1D_unconditional`) with zero custom axioms. Furthermore, in pure `Nat`, every ascending $3 \pmod 4$ streak (`n + 1 = 2^{m+1} q`) exits deterministically in $m$ steps onto the contractive $1 \pmod 4$ rail (`three_mod4_streak_exits_to_one_mod4`).
* **Formal Realization:** `collatz/ZeroRegimentEnforced1D.lean` (`canonical_unconditional`), `collatz/ZeroRegimentZRSpaceBridge.lean` (`syracuseProjected1D_unconditional`), and `collatz/CollatzStatement.lean` (`three_mod4_streak_exits_to_one_mod4`, `standardCollatz_of_odd_descent`).

---

## 3. Repository Architecture & Document Map (24 Verified Modules)

| Document / Module | Layer | Mathematical Role |
| :--- | :--- | :--- |
| **`docs/00_FOUNDATIONAL_CHARTER_AND_SYNTHESIS.md`** | Charter | Master synthesis of the 4 ZRC principles and two-sided closure architecture. |
| **`docs/01` – `docs/04`** | Core Theory | Foundational ZRC calculus, shell integrals, Jackson derivative, and continuum bridge. |
| **`docs/05_ADVANCED_MATHEMATICAL_TOOLS.md`** | Toolset Spec | Canonical specifications of $\mathfrak{J}_k^{(1)}$, $\mathfrak{J}_k^{(2)}$, $\mathcal{M}_k$, $G = E_\psi \circ T$, $\mathcal{L}_{\text{LASL}}$, $\mathcal{S}_{\text{screw}}$, and DAG Shell Graph. |
| **`foundation/ZeroRegimentFoundation.lean`** | Lean Core | Zero-free `ZRSpace` inductive universe (`6` faces, `8` corners, `45°` hinge) and `reflect_involutive`. |
| **`foundation/PeanoRefutation.lean`** | Lean Critique | Machine-checked proof that scalar `Nat` projections are lossy (`peano_projection_not_injective`). |
| **`collatz/ZeroRegimentCombined.lean`** | Lean Tower | Syracuse valuation tower, 3–5 exponential surplus, and 45-cell `ScrewState` bridge. |
| **`collatz/ZeroRegimentEnforced1D.lean`** | Lean 1D Pole | Paper 17 `Admissible1D`, `canonical_unconditional`, and `classicalUnprojected_not_admissible`. |
| **`collatz/ZeroRegimentEnforcedBridge.lean`** | Lean Cross-Link | Cross-verification linking `syracuse` and `canonicalReduce` across `4 ∣ 3n + 1` and `3 [MOD 4]`. |
| **`collatz/ZeroRegimentZRSpaceBridge.lean`** | Lean 3–5 Bridge | Non-vacuous, zero-axiom 3–5 orientation bridge (`syracuseProjected1D_unconditional`). |
| **`collatz/CollatzStatement.lean`** | Lean Pure-`Nat` | Pure-`Nat` statement (`StandardCollatzStatement`), finite `3 [MOD 4]` streak exit (`three_mod4_streak_exits_to_one_mod4`), and `standardCollatz_of_odd_descent`. |
| **`collatz/ARCHITECTURE.md`** | Architecture Map | End-to-end dependency diagram, full proof formulation, and kernel axiom audit index. |
