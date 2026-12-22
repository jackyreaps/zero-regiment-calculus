# 05 — Explicit Specification of Advanced Mathematical Tools in ZRC

**Author:** James Dean (JackyReaps)  
**Repository Layer:** Upper-Layer Toolset Reference (`docs/05` — Following `docs/01`–`04`)  
**Companion Lean Modules:** `Xfiles.LASLS.Anchor`, `ZeroRegimentMetricGeometry.lean`, `collatz/ZeroRegimentCombined.lean`, `collatz/ZeroRegimentEnforced1D.lean`, `collatz/ZeroRegimentEnforcedBridge.lean`, `collatz/ZeroRegimentZRSpaceBridge.lean`, `collatz/CollatzStatement.lean`

---

## 1. Purpose & Locked ZRC Naming Conventions

This document explicitly defines the **canonical mathematical tools** used across the Zero-Regiment Calculus (ZRC) suite to preserve structural invariants across multi-coordinate, algebraic, quadratic curvature, and shell-transition regimes. Every symbol and operator name below serves as the locked standard across all ZRC modules:

1. **The Upgraded Hierarchical Jacobian ($\mathfrak{J}_k^{(1)} := J_G$)** & **Second-Order Super Jacobian ($\mathfrak{J}_k^{(2)}$)**
2. **LASL Lower-Anchor Skew-Linear Stacking ($G = E_\psi \circ T$)** & **LASL Arithmetic Ceiling Filter ($\mathcal{L}_{\text{LASL}}$)**
3. **The 45-Cell Ternary Screw & TwinHead Algebra ($\mathcal{S}_{\text{screw}}$ / `ScrewState`)**
4. **ZRC-Upgraded Möbius Compactification ($\mathcal{M}_k$)** & **DAG Shell-Transition / Enforced 1D Projection (`syracuseProjected1D`)**

---

## 2. Tool I — The Upgraded Hierarchical Jacobian ($\mathfrak{J}_k^{(1)} := J_G$)

### 2.1 Mathematical Definition
Given a multi-coordinate map $G : R^n \to R^n$ over a commutative ring $R$, the first-order **Upgraded Hierarchical Jacobian** $\mathfrak{J}_k^{(1)}(X) := J_G(X)$ factors into a unit upper-triangular scale-anchor matrix $J_{E_\psi}$ composed over a unit lower-triangular cascade matrix $J_T$:

\[
\mathfrak{J}_k^{(1)}(X) = J_G(X) = J_{E_\psi}\bigl(T(X)\bigr) \cdot J_T(X)
\]

where:
* $J_T(X)$ is **unit lower-triangular** ($\operatorname{diag}(J_T) = (1, \dots, 1)$), governing sequential forward propagation from $x_1, \dots, x_{i-1}$ to $x_i$.
* $J_{E_\psi}(u)$ is **unit upper-triangular**, coupling the top anchor coordinate $u_1$ strictly to the cascaded outputs $u_2, \dots, u_n$.

### 2.2 Core Invariants
1. **Unimodular Volume Preservation ($\det \mathfrak{J}_k^{(1)} = 1$):** Over any commutative ring $R$, $\det J_G(X) = \det J_{E_\psi}(T(X)) \cdot \det J_T(X) = 1 \cdot 1 = 1$ (`Xfiles.LASLS.Anchor.det_upper_mul_lower`).
2. **Refutation of Unfactored First-Row Refinements:** Coupling $P_1$ directly to raw inputs without factoring through $T(X)$ ($P_1 = x_1 + \alpha x_2$, $P_2 = x_2 + c x_1$) breaks unimodularity ($\det J_G = 1 - \alpha c$) and destroys injectivity (`Xfiles.LASLS.refined6_not_injective`).
3. **Discrete 2-Adic Contraction Determinant:** Across $k$ odd steps with cumulative 2-adic valuation $S_k = \sum_{i=0}^{k-1} \nu_2(3 T^i(n) + 1)$, the local residue fiber scales by $\det J_k(n) = 3^k / 2^{S_k}$, contracting across shell boundaries whenever $2 \cdot 3^k \le 2^{S_k}$.

---

## 3. Tool II — LASL Anchor Factorization ($G = E_\psi \circ T$)

### 3.1 Mathematical Definition
**Lower-Anchor Skew-Linear Stacking (LASLS)** realizes the Hierarchical Jacobian over arbitrary commutative rings $R$ and finite fields $\mathbb{F}_q$:
* **Lower Tame Cascade ($T$):** $P_i(X) = x_i + g_{i-1}(x_1, \dots, x_{i-1})$ for $i = 2, \dots, n$.
* **Repaired Upper Anchor ($E_\psi$):** $P_1(X) = x_1 + \psi\bigl(P_2(X), \dots, P_n(X)\bigr)$.

### 3.2 Structural Properties
* **Explicit $O(n)$ Sequential Inverse:** Given unmixed $Y = (y_1, \dots, y_n)^\top$, $\hat{x}_1 = y_1 - \psi(y_2, \dots, y_n)$ recovers the anchor coordinate directly, followed by back-substitution $\hat{x}_i = y_i - g_{i-1}(\hat{x}_1, \dots, \hat{x}_{i-1})$ (`Xfiles.LASLS.Anchor.decrypt_encrypt_refined_fixed`).
* **Admissible Perturbation Boundary:** External perturbations $\Pi(X)$ preserve cascade invertibility iff each $\Pi_i$ ($i \ge 2$) depends only on $x_1, \dots, x_{i-1}$ and the anchor equation $a_y(t) = y_1$ remains uniquely solvable (`Xfiles.LASLS.Anchor.decryptAnchor_encrypt_of_solve`).

---

## 4. Tool III — The 45-Cell Ternary Screw & TwinHead Algebra ($\mathcal{S}_{\text{screw}}$ / `ScrewState`)

### 4.1 Mathematical Definition
The **45-Cell Screw State** (`ZeroRegimentCombined.ScrewState`) tracks coupled modular, ternary, and dyadic dynamics:

\[
\mathcal{S}_{\text{screw}} = \bigl(\text{val},\; \text{pin} \in \mathbb{Z}/5\mathbb{Z},\; \text{head} \in \{\text{geometric}, \text{debt}\},\; \text{torsion} \in \mathbb{Z},\; \text{phase} \in \mathbb{N},\; \text{debt} \in \mathbb{N},\; \text{cumVal} \in \mathbb{N}\bigr)
\]

### 4.2 Operational Mechanics
1. **45-Cell Periodicity ($\operatorname{lcm}(5, 9) = 45$):** Combines 5-fold pentagonal pin rotation (`Pin5 := Fin 5`) with 9-fold ternary residue orientation (`val % 9`) to lock cycle phase at `phase % 45 = 0`.
2. **TwinHead Mode Switching:**
   * `TwinHead.geometric` ($\nu_2(3n+1) = 1$): Tracks trailing-one runs ($n \equiv 7 \pmod 8$), bounded strictly by $r < \nu_2(n + 1)$ (`pure_val1_run_bounded`).
   * `TwinHead.debt` ($\nu_2(3n+1) \ge 2$): Triggers on contractive pin drops ($n \equiv 1, 5 \pmod 8$), discharging accumulated `debt` by $v - 1$.
3. **3–5 Exponential Surplus Law:** Over any trajectory block of length $k$ with cumulative valuation $S = \text{cumVal}$, $8k + 5 \le 5S \implies 2 \cdot 3^k \le 2^S$ (`exp_surplus_of_linear_valuation`).

---

## 5. Tool IV — DAG Shell-Transition Graph, Enforced 1D Projection & Pure-`Nat` Streak Exit

### 5.1 Mathematical Definition
* **DAG Shell-Transition Graph:** Partitions transitions across bit-width shells $d = \lfloor \log_2 n \rfloor + 1$ (`activeWidth n`) so contractive steps ($2 \le \nu_2(3n+1)$) form directed edges strictly reducing $n$ (`syracuse n < n`) and shell width (`activeWidth (syracuseProjected1D n) < activeWidth n` on $n \equiv 5 \pmod 8$).
* **3–5 Orientation Reflection (`syracuseProjected1D`):** Projects the higher-dimensional cubic cell closure (`6 = 2 · 3` faces, `8 = 2³` corners, `45°` hinge) onto strict 1D `Nat`:
  * Even $n > 1$: inward normal division $n / 2$.
  * $n \equiv 1 \pmod 4$: exact `syracuse n` (`syracuseProjected1D_eq_syracuse_of_mod4_eq_one`).
  * $n \equiv 3 \pmod 4$: absorbs the exact $n + 1$ ascending gap `(3n + 1)/2 - (n - 1)/2 = n + 1` (`ascending_rail_exact_gap`) onto the `-1` corner rail `(n - 1) / 2`.
* **Exact `n + 1` Streak-Exit Law (`CollatzStatement.lean`):** For compressed ascending steps `ascendStep n = (3n + 1) / 2` along the $n \equiv 3 \pmod 4$ rail, `ascendStep n + 1 = 3 · ((n + 1) / 2)` (`three_mod4_step_succ_eq`). Whenever $n + 1 = 2^{m+1} \cdot q$ ($q$ odd), exactly $m$ ascending steps satisfy `iterate ascendStep m n + 1 = 3^m · (2q) ≡ 2 [MOD 4]`, exiting deterministically onto the contractive $1 \pmod 4$ rail (`three_mod4_streak_exits_to_one_mod4`).

### 5.2 Terminal 1D Closure (`Admissible1D`)
`syracuseProjected1D` satisfies `Admissible1D` (`pin_one`, `contained`, `strict_drop`) with zero custom axioms, yielding parameter-free collapse `syracuseProjected1D_unconditional` (`[propext, Classical.choice, Quot.sound]`).

---

## 6. Higher-Order Curvature, Critical-Point Compactification & Scale-Lock Extensions

To ensure uniform notation across all ZRC domains (discrete dynamical orbits, algebraic ring cascades, and arithmetic height lattices), Tools I–IV extend canonically to higher-order quadratic and $p$-adic shell regimes under the following locked naming conventions:

### 6.1 Second-Order Super Jacobian ($\mathfrak{J}_k^{(2)}$) — Quadratic Curvature Preservation
* **Canonical Name & Symbol:** **ZRC Super Jacobian** ($\mathfrak{J}_k^{(2)}$), extending the first-order Hierarchical Jacobian ($\mathfrak{J}_k^{(1)} := J_{E_\psi} \cdot J_T$).
* **General Definition:** Given a shell-stratified coordinate map $\Phi : \mathcal{V}_k \to \mathcal{H} \otimes \mathcal{S}_k$ equipped with a quadratic height or energy pairing $\langle \cdot, \cdot \rangle_{\mathcal{Q}}$ (satisfying $\hat{h}([m]P) = m^2 \hat{h}(P)$), first-order linearization $J_{ij} = \partial \Phi_i / \partial u_j$ discards second-order curvature and projects curved shells onto a flat Euclidean inner product—violating non-flat metric structure (`ZeroRegimentMetricGeometry.no_euclidean_inner_product_for_triadic_norm`). The second-order Super Jacobian preserves curvature via the coupled jet tensor:
  \[
  \mathfrak{J}_k^{(2)}(u_1, \dots, u_r) := \left(\frac{\partial \Phi_i}{\partial u_j}\right)_{1 \le i,j \le r} \oplus \left(\frac{1}{2}\frac{\partial^2 \Phi_i}{\partial u_j \partial u_\ell}\right)_{1 \le i,j,\ell \le r}
  \]
  subject to the **ZRC Quadratic Isometry Constraint**:
  \[
  \left\langle \mathfrak{J}_k^{(2)}(u), \mathfrak{J}_k^{(2)}(v) \right\rangle_{\mathcal{Q}} = \mathcal{Q}_k(u, v), \qquad \left\| \mathcal{Q}_k(u, u) - \hat{h}(\Phi(u)) \right\|_{\mathcal{S}_k} = 0
  \]
* **Invariant:** Preserves positive-definiteness and strict regulator non-degeneracy ($\det(\mathcal{Q}_k(e_i, e_j))_{1 \le i,j \le r} > 0$) across higher-rank ($r \ge 2$) coupled coordinates.

### 6.2 ZRC-Upgraded Möbius Operator ($\mathcal{M}_k$) — Critical-Point Shell Compactification
* **Canonical Name & Symbol:** **ZRC-Upgraded Möbius Operator** ($\mathcal{M}_k$), paired with the **Shell Reflection Involution** $J_k(x) = \frac{S_0^2 b^{2k-1}}{x}$ on $\mathcal{S}_k = (S_0 b^{k-1}, S_0 b^k]$ with boundary $\partial_0 \mathcal{S}_k = \{S_0 b^{k-1}, S_0 b^k\}$.
* **General Definition:** Around any critical point $s = s_0$, $\mathcal{M}_k$ maps local analytic jets into shell $\mathcal{S}_k$ via:
  \[
  \mathcal{M}_k(s) := \frac{\alpha_k(s - s_0) + \beta_k}{\gamma_k(s - s_0) + \delta_k}
  \]
  governed by two invariants:
  1. **Shell Determinant Lock:** $\alpha_k \delta_k - \beta_k \gamma_k = \pm S_0^2 b^{2k}$.
  2. **Involution Commutation:** $\mathcal{M}_k \circ J_k = J_k \circ \mathcal{M}_k$ on $\mathcal{S}_k$, forcing $\mathcal{M}_k(s_0) = \beta_k / \delta_k \in \partial_0 \mathcal{S}_k$ and trapping non-vanishing leading derivatives inside $\mathcal{S}_k^{\otimes r}$ without zero collapse.

### 6.3 LASL Arithmetic Ceiling Filter ($\mathcal{L}_{\text{LASL}}$) — Local-to-Global Scale Lock
* **Canonical Name & Symbol:** **ZRC-Upgraded LASL Filter** ($\mathcal{L}_{\text{LASL}}$), extending algebraic Lower-Anchor Skew-Linear Stacking ($G = E_\psi \circ T$) to local $p$-adic valuation fibers.
* **General Definition:** Given a prime-indexed denominator depth function $\operatorname{level}_p(P)$ and a deterministic shell ceiling $L_{\max}(k, N) := \lceil \log_b(S_0 b^k \cdot N) \rceil$, $\mathcal{L}_{\text{LASL}}$ filters global sections across all local completions by bounding valuation depth:
  \[
  \mathcal{L}_{\text{LASL}}(\mathbf{v}) := \bigcap_p \left\{ P_p \;\middle\vert\; \operatorname{red}_p(P_p) \equiv a_p \pmod{\mathcal{S}_k}, \; \operatorname{level}_p(P_p) \le L_{\max}(k, N) \right\}
  \]
* **Invariant:** Truncates unbounded $p$-adic denominator drift across local fibers and locks continuous shell directions onto finitely many discrete global generators.

---

## 7. Unified ZRC Naming & Cross-Reference Matrix

| Canonical Tool Name | Primary Symbol | Core Invariant | Lean 4 / Repo Reference |
| :--- | :--- | :--- | :--- |
| **Upgraded Hierarchical Jacobian** | $\mathfrak{J}_k^{(1)}$ ($J_G$) | $\det J_G = \det J_{E_\psi} \cdot \det J_T = 1$ | `Xfiles.LASLS.Anchor.det_upper_mul_lower` |
| **ZRC Super Jacobian (2nd-Order)** | $\mathfrak{J}_k^{(2)}$ | $\langle \mathfrak{J}_k^{(2)}(u), \mathfrak{J}_k^{(2)}(v) \rangle_{\mathcal{Q}} = \mathcal{Q}_k(u, v)$ | `ZeroRegimentMetricGeometry.lean` / `docs/05` §6.1 |
| **LASL Anchor & Scale-Lock Filter** | $G = E_\psi \circ T$, $\mathcal{L}_{\text{LASL}}$ | $O(n)$ sequential inverse & $\operatorname{level}_p \le L_{\max}(k, N)$ | `Xfiles.LASLS.Anchor` / `docs/05` §3 & §6.3 |
| **ZRC-Upgraded Möbius Operator** | $\mathcal{M}_k$ ($J_k$-commuting) | $\mathcal{M}_k(s_0) \in \partial_0 \mathcal{S}_k$, $\alpha_k \delta_k - \beta_k \gamma_k = \pm S_0^2 b^{2k}$ | `ZeroRegimentFoundation.lean` / `docs/05` §6.2 |
| **45-Cell Screw & TwinHead Algebra** | $\mathcal{S}_{\text{screw}}$ (`ScrewState`) | $8k + 5 \le 5S \implies 2 \cdot 3^k \le 2^S$ | `ZeroRegimentCombined.exp_surplus_of_linear_valuation` |
| **DAG & Enforced 1D Projection** | `canonicalReduce`, `syracuseProjected1D` | `Admissible1D` (`0` custom axioms) & `3 [MOD 4]` streak exit | `ZeroRegimentZRSpaceBridge.lean`, `CollatzStatement.lean` |
