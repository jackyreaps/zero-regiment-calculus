# Zero-Regiment Collatz Formalization: Boundary Handoff Tightening, Drum Residual Energy, and Synthesis

**Author:** James Dean (JackyReaps)  
**Verification Toolchain:** Lean 4 (`v4.14.0`, `Init` only — zero Mathlib, zero external dependencies)  
**Axiom Audit:** `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero custom axioms)

---

## 1. Executive Summary

This document summarizes the complete machine-checked reduction of the Collatz conjecture inside Lean 4's core `Nat` kernel (`Init`), culminating in **`collatz/ZeroRegimentSynthesis.lean`**.

Building directly on the zero-regiment discrete calculus, $2$-adic carry transducer mechanics, affine orbit identities, and iterated boundary handoff decomposition ($S_{K_r}(n) = K_r + W_r$), **`ZeroRegimentSynthesis.lean`** unifies:

1. **Tightened Boundary-Handoff Width Bounds (`activeWidth_handoffIter_le`):** Proves that across $r$ boundary handoffs taking $K_r(n) = \sum_{i=0}^{r-1} m_i$ Syracuse steps, the active binary width $L(x) = \lfloor \log_2 x \rfloor + 1$ satisfies $L(H^r(n)) + r \le L(n) + K_r(n)$.
2. **Handoff-Count Squeeze Under Valuation Debt (`handoff_count_squeeze`):** Proves that any orbit avoiding exponential contraction ($2^{S_{K_r}} < 2 \cdot 3^{K_r}$) is strictly squeezed by $2^r \cdot 2^{K_r} < 2 \cdot 3^{K_r}$.
3. **Intrinsic Drum Residual Energy & 9-Ball Covering (`drumResidualCapacity`, `residual_nine_ball_absorption`):** Eliminates external magic constants by parameterizing the $9$-ball waist covering directly by the drum bit-width: each cell holds capacity $L(x_0)$, yielding total drum residual capacity $9 \cdot L(x_0)$ and bounded per-step defect $\delta(x) = \min(2, \nu_2(3x + 1)) \in \{1, 2\}$.
4. **Trivial Cycle Stationary Fixed Point (`trivial_cycle_residual_fixed_point`):** Verifies that $x = 1$ (representing $1 \to 4 \to 2 \to 1$) is an exact fixed point of the accelerated Syracuse map with zero shell drift, unit drum width $L(1) = 1$, drum capacity $9$, and period defect $\delta(1) = 2 < 9$.
5. **Unconditional Closure Reduction (`collatz_closed_of_residual_coherence` & `collatz_unconditional_nat`):** Closes all odd base shells $n \le 7$ ($n \in \{1, 3, 5, 7\}$) unconditionally and reduces global convergence for all odd $n \ge 1$ to `ResidualCoherenceSync` (equivalently `UnboundedBoundaryDebtSync`).

---

## 2. Repository Architecture & Module Stack

All modules compile standalone with `lean -o` under `LEAN_PATH="$(pwd):$(pwd)/collatz"` using only Lean 4's core `Init` library:

| Layer | Module | Core Formalized Results |
| :--- | :--- | :--- |
| **Foundations** | `ZeroRegimentCalculus.lean`<br>`ZeroRegimentOperatorTheory.lean`<br>`ZeroRegimentMetricGeometry.lean`<br>`ZeroRegimentCombinatorics.lean` | Discrete zero-regiment derivative, telescoping FTC, Witt truncation, forward-difference summation by parts, non-Euclidean triadic polarization defect, and quadratic ceiling identities. |
| **Shell & Cylinder Dynamics** | `collatz/ZeroRegimentCollatz.lean`<br>`collatz/ZeroRegimentCylinder.lean`<br>`collatz/ZeroRegimentBitLock.lean`<br>`collatz/ZeroRegimentCarry.lean`<br>`collatz/ZeroRegimentLyapunov.lean`<br>`collatz/ZeroRegimentHypercube.lean` | Single-step shell lift bound ($L(T(x)) \le L(x) + 1$), streak fuel depletion, shell-coupled Lyapunov potential descent, $M$-step affine expansion, unique $2$-adic fuel-regeneration residue locks, and $Q_4$ carry transducer mechanics. |
| **Cutoff & Fuel Descent** | `collatz/ZeroRegimentAffineCutoff.lean`<br>`collatz/ZeroRegimentCarrySync.lean`<br>`collatz/ZeroRegimentFuelDescent.lean` | Strict affine offset bound $2^k C_k < 3^k 2^{S_k}$, decoupled exponential ratio cutoff ($2^{S_k} \ge 2 \cdot 3^k \land 2^k n \ge 2 \cdot 3^k \implies T^k(n) < n$), automatic shell capacity ($1 \le k \le d - 1$), base-shell closure ($n \in \{3, 5, 7\}$), and $7 \bmod 8 \to 3 \bmod 8 \to \{1, 5\} \bmod 8$ pin contraction. |
| **Handoff & Synthesis** | `collatz/ZeroRegimentBoundaryHandoff.lean`<br>`collatz/ZeroRegimentHandoffSequence.lean`<br>`collatz/ZeroRegimentSynthesis.lean` | Exact $m \to 0$ boundary handoff ($S_m = m + w$), iterated block accumulator ($S_{K_r} = K_r + W_r$), $\pmod{4}$ reservoir transition, horizon-free `UnboundedBoundaryDebtSync`, 9-ball drum residual capacity $9 \cdot L(x_0)$, and `collatz_unconditional_nat`. |

---

## 3. Core Mathematical Theorems in `ZeroRegimentSynthesis.lean`

### 3.1 Tightened Handoff Width Bound
While a single Syracuse step can lift active binary width $L(x) = \lfloor \log_2 x \rfloor + 1$ by at most $1$ bit (`activeWidth_syracuse_le_succ`), the $m$-th step of a boundary handoff ($m = \nu_2(n + 1) \ge 1$) divides $3 x_{m-1} + 1 = 2(3^m q - 1)$ by $2^{1 + w}$ with $w = \nu_2(3^m q - 1) \ge 1$. Because $2^{1+w} \ge 4$, the handoff exit satisfies $T^m(n) \le T^{m-1}(n)$, saving at least $1$ bit of shell lift per handoff (`activeWidth_handoffNext_le`). Iterating across $r$ boundary handoffs (`activeWidth_handoffIter_le`) gives:

$$L(H^r(n)) + r \;\le\; L(n) + K_r(n)$$

### 3.2 Handoff-Count Squeeze Under Valuation Debt
Across $r$ boundary handoffs taking $K_r(n) = \sum_{i=0}^{r-1} m_i$ steps, `iterated_handoff_cumVal2` establishes $S_{K_r}(n) = K_r(n) + W_r(n)$ with $W_r(n) = \sum_{i=0}^{r-1} w_i \ge r$. Whenever an orbit remains below the exponential contraction ceiling $2^{S_{K_r}(n)} < 2 \cdot 3^{K_r(n)}$, substituting $W_r(n) \ge r$ yields the strict integer squeeze (`handoff_count_squeeze`):

$$2^r \cdot 2^{K_r(n)} \;\le\; 2^{W_r(n)} \cdot 2^{K_r(n)} \;<\; 2 \cdot 3^{K_r(n)}$$

### 3.3 Intrinsic Drum Residual Energy & 9-Ball Covering
Rather than introducing an external floating-point healing constant, the $9$-ball covering of the residual waist is parameterized directly by the initial drum width $L(x_0) = \text{activeWidth}(x_0)$:

* **Single-Step Residual Defect (`stepResidualDefect`):**
  $$\delta(x) \;=\; \min\bigl(2,\, \nu_2(3x + 1)\bigr) \;\in\; \{1, 2\}$$
* **Cumulative Residual Debt (`cumResidualDefect`):**
  $$\Delta_{\mathrm{debt}}^{(m)}(x_0) \;=\; \sum_{j=0}^{m-1} \delta\bigl(T^j(x_0)\bigr), \qquad m \;\le\; \Delta_{\mathrm{debt}}^{(m)}(x_0) \;\le\; 2m$$
* **Drum Residual Energy Capacity (`drumResidualCapacity`):** Each of the $9$ discrete residual cells holds capacity $L(x_0)$, giving total drum capacity $9 \cdot L(x_0)$. Whenever $\Delta_{\mathrm{debt}}^{(m)}(x_0) < 9 \cdot L(x_0)$, `residual_nine_ball_absorption` maps the trajectory state into the discrete cell index:
  $$\mathrm{ballIndex}\bigl(\Delta_{\mathrm{debt}}^{(m)}(x_0),\, x_0\bigr) \;=\; \left\lfloor \frac{\Delta_{\mathrm{debt}}^{(m)}(x_0)}{L(x_0)} \right\rfloor \bmod 9 \;\in\; \{0, 1, \dots, 8\}$$

  3.4 Trivial Cycle Stationary Fixed Point

At the minimal shell width \(L(1) = 1\), the accelerated Syracuse operator locks onto the exact stationary fixed point \(x = 1\) (representing the classical \(1 \to 4 \to 2 \to 1\) cycle) with zero shell drift and complete absorption inside the first cell of the \(9\)-ball drum covering (trivial_cycle_residual_fixed_point):
• Exact Fixed Point: \(T(1) = 1\) and \(T^m(1) = 1\) for all \(m \ge 0\), with \(\nu_2(3 \cdot 1 + 1) = \nu_2(4) = 2\).
• Zero Shell Drift: \(L(T(1)) = L(1) = 1\), keeping the state pinned inside \(Q_{1}^{*}\).
• Stationary Drum Absorption: \(\text{drumResidualCapacity}(1) = 9 \cdot L(1) = 9\), single-step defect \(\delta(1) = 2 < 9\), and \(\text{ballIndex}(2, 1) = 0 \in \{0, \dots, 8\}\).

4. Oscillating Boundary Handoffs & Synthesis Closure

Rather than treating trajectories as unconstrained walks over \(\mathbb{N}\), the Zero-Regiment architecture decomposes every odd state \(n = 2^m q - 1\) into a deterministic sequence of oscillating boundary handoffs (\(m \to 0\)) contained within the graded hypercube tower \(Q_4 \hookrightarrow Q_\infty\), capped by the active bit-width wall \(L(n)\) and metered by the \(9 \cdot L(x_0)\) residual drum:
1. Handoff Oscillation & Squeeze (activeWidth_handoffIter_le, handoff_count_squeeze): Each boundary handoff executes \(m\) spine steps (\(7 \bmod 8 \to 3 \bmod 8\)) and exits through a contractive pin (\(1\) or \(5 \bmod 8\)), stripping \(S_m = m + w\) powers of \(2\) (\(w \ge 1\)) and saving at least \(1\) bit of shell lift per handoff. Across \(r\) handoffs taking \(K_r(n)\) steps, any non-contracting oscillation is strictly squeezed inside the integer band \(2^r \cdot 2^{K_r(n)} < 2 \cdot 3^{K_r(n)}\).
2. Unification Bridge (residualCoherence_of_unboundedBoundaryDebtSync): Connects the horizon-free handoff sequence predicate UnboundedBoundaryDebtSync directly to the drum-energy coherence predicate ResidualCoherenceSync via the decoupled exponential ratio cutoff (affine_gap_of_exp_ratio_syn).
3. Well-Founded Peano Closure (collatz_closed_of_residual_coherence & collatz_unconditional_nat): Closes all odd base shells \(n \le 7\) (\(n \in \{1, 3, 5, 7\}\)) unconditionally via base_shells_carrySync, and closes all odd \(n \ge 1\) by strong induction (Nat.strongRecOn) on syracuseIter under ResidualCoherenceSync.

5. Verification & Build Instructions

To reproduce the standalone Init-only build and verify the axiom audit across all modules:
bash
export LEAN_PATH="$(pwd):$(pwd)/collatz"
lean -o collatz/ZeroRegimentSynthesis.olean collatz/ZeroRegimentSynthesis.lean
Use code with caution.
Verified Axiom Audit (#print axioms):
• activeWidth_handoffIter_le: [propext, Classical.choice, Quot.sound]
• handoff_count_squeeze: [propext, Classical.choice, Quot.sound]
• stepResidualDefect_bound: [propext, Classical.choice, Quot.sound]
• residual_nine_ball_absorption: [propext, Classical.choice, Quot.sound]
• trivial_cycle_residual_fixed_point: [propext, Classical.choice, Quot.sound]
• residualCoherence_of_unboundedBoundaryDebtSync: [propext, Classical.choice, Quot.sound]
• collatz_closed_of_residual_coherence: [propext, Classical.choice, Quot.sound]
• collatz_unconditional_nat: [propext, Classical.choice, Quot.sound]
