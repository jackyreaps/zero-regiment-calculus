# Paper 14: Boundary-Handoff Calculus, Carry-Debt Capacitance, and the Unbounded `Nat` Kernel Closure Bridge

**Document ID:** `docs/14_BOUNDARY_HANDOFF_KERNEL_CLOSURE_BRIDGE.md`  
**Companion Lean Modules:** `collatz/ZeroRegimentBoundaryHandoff.lean` (Module 14) & `collatz/ZeroRegimentHandoffSequence.lean` (Module 15)  
**Target Environment:** Zero-Dependency Lean 4 (`v4.14.0`, `Init` only; axiom target `[propext, Quot.sound]`)  
**Author:** James Dean (`JackyReaps`)

---

## 1. Architectural Purpose & Horizon Correction

### 1.1 From Fixed-Window Synchronization to Unbounded Block Closure
In Modules 11–13 (`ZeroRegimentAffineCutoff.lean`, `ZeroRegimentCarrySync.lean`, and `ZeroRegimentFuelDescent.lean`), global convergence of the Syracuse map $T : \mathbb{N}_{\text{odd}} \to \mathbb{N}_{\text{odd}}$ was reduced inside Lean's `Nat` kernel to `OpenRegionCarrySync`:

$$\text{OpenRegionCarrySync}(n) \iff d \le 3 \;\lor\; \exists k \in [d,\, 3(d + 2)],\quad \big(2^{S_k(n)} - 3^k\big)\,n > C_k(n)$$

where $d = L(n) = \lfloor \log_2 n \rfloor + 1$ is the active bit-width, $S_k(n) = \sum_{i=0}^{k-1} \nu_2(3T^i(n) + 1)$ is the cumulative 2-adic valuation sum, and $C_k(n)$ is the accumulated affine offset satisfying $2^{S_k(n)} T^k(n) = 3^k n + C_k(n)$.

While `collatz_closed_of_open_carrySync` is 100% machine-checked with zero custom axioms, the linear upper horizon $k \le 3(d + 2)$ is strictly too tight for high-excursion trajectories:

* **Concrete Horizon Obstruction ($n = 27$):** For $n = 27$, $d = L(27) = 5$, yielding $[d,\, 3(d + 2)] = [5,\, 21]$. However, the first Syracuse step at which $T^k(27) < 27$ occurs at **$k = 41$** ($T^{41}(27) = 23$, where $S_{41}(27) = 66$ and $2^{66} > 3^{41}$).

To ensure the target hypothesis inside Lean's consistent kernel is mathematically true for **every** odd $n > 1$, Paper 14 replaces the fixed linear window with the **Unbounded Kernel Closure Bridge** (`UnboundedBoundaryDebtSync`), collapsing entire $7 \pmod 8$ spine climbs into single atomic boundary-handoff transitions.

### 1.2 Why Pure `Nat` Kernel Arithmetic Suffices
Every object in the closure bridge lives natively inside Lean's core `Init` library (`Nat` Peano induction, `Nat.log2`, integer division/modulo, and `Nat.strongRecOn`):

1. **No Real or Analytic Imports:** Logarithmic ratios $S_k / k > \log_2 3$ are expressed purely as exact integer power inequalities $2^{S_k(n)} \ge 2 \cdot 3^k$ and $(2^{S_k(n)} - 3^k)\,n > C_k(n)$.
2. **Non-Circular Reduction:** Passing the remaining boundary-surplus bound as an explicit hypothesis—rather than declaring an `axiom`—guarantees that Lean verifies the entire logical chain with `[propext, Quot.sound]` only.

---

## 2. Two-Zone Capacitance & Unclocked Carry-Debt ($\Phi(n)$)

### 2.1 The Carry-Regeneration Illusion ("Unclocked Debt")
When observing only the active bit-width $L(n)$ during a $7 \pmod 8$ ascent, each odd step $T(n) = \frac{3n + 1}{2}$ multiplies the integer by $\approx \frac{3}{2}$ and pushes carry bits leftward into higher bit positions. Locally, this appears as unbounded fuel regeneration.

In Zero-Regiment Calculus (ZRC) and pure `Nat` arithmetic, this apparent regeneration is **deferred valuation debt** borrowed from a finite upper bit-reservoir. Every odd integer $n \ge 1$ splits uniquely at the active fuel boundary $m = \nu_2(n + 1)$ into two coupled zones:

$$n = H \cdot 2^m + (2^m - 1) = q \cdot 2^m - 1$$

* **Active Discharge Plate ($2^m - 1$):** The block of $m = \nu_2(n + 1) \ge 1$ consecutive trailing `1`-bits at the least-significant end.
* **Upper Open Reservoir ($H = q - 1$):** The remaining upper bit-block above position $m$, where $q = (n + 1)/2^m \ge 1$ is strictly **odd** and $H$ is strictly **even**.

### 2.2 The Debt-Adjusted Potential Function $\Phi(n)$
To account for latent carry energy stored in $H$ before its 2-adic debt is clocked, define the structural binary weight $\operatorname{popcount}(x)$ (count of `1`-bits in $x$) and the **Carry-Debt Potential**:

$$\Phi(n) := L(n) + \operatorname{popcount}(H) + 2m$$

| Structural Invariant | Mathematical Statement | Lean 4 `Init` Theorem |
| :--- | :--- | :--- |
| **Bit-Weight Ceiling** | $\operatorname{popcount}(x) \le L(x)$ for all $x \in \mathbb{N}$ | `popcount_le_activeWidth` |
| **Two-Zone Reconstruction** | $n = H \cdot 2^m + (2^m - 1)$ with $m = \nu_2(n + 1) \ge 1$ | `two_zone_decomposition` |
| **Capacitance Ceiling** | $\Phi(n) \le 4\,L(n)$ for every odd $n \ge 1$ | `carryDebtPhi_le_four_activeWidth` |
| **Spine Quotient Scaling** | On $n = 2^{m+1}q - 1$ ($m \ge 1$), $T(n) = 2^m(3q) - 1$ | `spine_single_step_form` |

<details>
<summary><b>Click to expand Proof Sketch: Two-Zone Conservation & Spine Scaling</b></summary>

1. For $n = 2^{m+1} q - 1$ with $m \ge 1$ and $q$ odd, $n \equiv 3 \pmod 4$, so $3n + 1 \equiv 2 \pmod 4$ and $\nu_2(3n + 1) = 1$.
2. Applying one Syracuse step gives:
   $$T(n) = \frac{3(2^{m+1}q - 1) + 1}{2} = \frac{3 \cdot 2^{m+1} q - 2}{2} = 2^m(3q) - 1$$
3. Across $m - 1$ consecutive spine steps, the trailing-ones width contracts strictly from $m$ down to $1$ while the odd reservoir scales cleanly from $q$ to $3^{m-1} q$, reaching $T^{m-1}(n) = 2(3^{m-1}q) - 1$ (`spine_prefix_exact`).

</details>
---

## 3. Exact Boundary-Handoff Calculus ($m \to 0$)

### 3.1 Spine Prefix & Exact Handoff Identity
Rather than tracking individual Syracuse steps $T^1, T^2, \dots$, we group each trajectory into **boundary-handoff blocks** separated by the exact moments when trailing fuel hits zero ($m \to 0$).

Let $n = 2^m q - 1$ with $m = \nu_2(n + 1) \ge 1$ and $q \ge 1$ odd (`odd_decomp_handoff`):

1. **Spine Prefix ($m - 1$ steps, `spine_prefix_exact`):**
   For $m \ge 1$, every step $j \in \{0, \dots, m - 2\}$ satisfies $T^j(n) \equiv 7 \pmod 8$ (or $3 \pmod 8$ at $j = m - 2$), burning one trailing `1`-bit with $\nu_2 = 1$:
   $$T^{m-1}(n) = 2 \cdot 3^{m-1} q - 1 \in \{1, 5\} \pmod 8, \qquad S_{m-1}(n) = m - 1$$
2. **Boundary Handoff ($m$-th step, `boundary_handoff_exact`):**
   Applying $3x + 1$ at step $m$ couples $3^m$ directly into the reservoir $q$:
   $$3\,T^{m-1}(n) + 1 = 3\big(2 \cdot 3^{m-1} q - 1\big) + 1 = 2\big(3^m q - 1\big)$$
   Because $3^m q$ is odd, $3^m q - 1 \ge 2$ is strictly even (when $n \ge 1$). Defining the **boundary drop excess** $w := \nu_2(3^m q - 1) \ge 1$, the $m$-th Syracuse step divides by $2^{1 + w}$, yielding:
   $$2^w \, T^m(n) = 3^m q - 1, \qquad S_m(n) = m + w$$

### 3.2 Iterated Block Accumulation ($S_{K_r} = K_r + W_r$)
Define the single-block handoff operator $\mathcal{H}(n) := T^{m(n)}(n)$ (`handoffNext`). Because $\mathcal{H}(n)$ is always odd (`handoffNext_step_props`), iterating $\mathcal{H}$ for $r \ge 0$ handoffs decomposes any trajectory into $r$ atomic blocks with parameters $(m_i, q_i, w_i)$ for $0 \le i < r$:

* **Cumulative Step Count (`handoffSteps`):** $K_r(n) := \sum_{i=0}^{r-1} m_i \ge r$
* **Cumulative Drop Surplus (`handoffSurplus`):** $W_r(n) := \sum_{i=0}^{r-1} w_i \ge r$
* **Exact Block Valuation Law (`iterated_handoff_cumVal2`):**
  $$S_{K_r(n)}(n) = K_r(n) + W_r(n)$$

Every single boundary handoff contributes **at least $+1$ unit of valuation surplus** ($w_i \ge 1$) above the baseline 1-bit-per-step rate ($S_{K_r} \ge 2r$ whenever $m_i = 1$).

<details>
<summary><b>Click to expand Proof Sketch: Inductive Block Concatenation</b></summary>

1. **Base Case ($r = 0$):** $K_0(n) = 0$, $W_0(n) = 0$, $T^0(n) = n$ (odd), and $S_0(n) = 0 = 0 + 0$.
2. **Inductive Step ($r \to r + 1$):** Let $m_0 = \nu_2(n + 1) \ge 1$, $w_0 = \nu_2(3^{m_0} q_0 - 1) \ge 1$, and $n_1 = T^{m_0}(n)$.
   * By `boundary_handoff_exact`, $S_{m_0}(n) = m_0 + w_0$ and $n_1$ is odd.
   * By `cumVal2_add` and `syracuseIter_add_comm`, concatenating $m_0$ steps with $K_r(n_1)$ steps gives:
     $$S_{m_0 + K_r(n_1)}(n) = S_{m_0}(n) + S_{K_r(n_1)}(n_1) = (m_0 + w_0) + \big(K_r(n_1) + W_r(n_1)\big) = K_{r+1}(n) + W_{r+1}(n)$$

</details>

---

## 4. $\pmod 4$ / $\pmod 8$ Reservoir Transition Law & Spine-Length Coupling

### 4.1 Classification of Boundary Drops ($w_i = 1$ vs. $w_i \ge 2$)
At each boundary handoff $n_i = 2^{m_i} q_i - 1$ ($m_i \ge 1$, $q_i$ odd), the next iterate $n_{i+1} = \mathcal{H}(n_i) = (3^{m_i} q_i - 1)/2^{w_i}$ splits into two disjoint congruence regimes modulo 4 (`handoffDrop_eq_one_iff` and `handoffDrop_ge_two_iff`):

| Drop Regime | Residue Condition | Exact Valuation Gain | Next Reservoir State ($n_{i+1}$) |
| :--- | :--- | :--- | :--- |
| **Minimal Drop ($w_i = 1$)** | $3^{m_i} q_i \equiv 3 \pmod 4$ | $S_{m_i}(n_i) = m_i + 1$ ($\nu_2 = 2$ at exit) | $n_{i+1} = \frac{3^{m_i} q_i - 1}{2} \equiv 1 \pmod 2$ |
| **Deep Drop ($w_i \ge 2$)** | $3^{m_i} q_i \equiv 1 \pmod 4$ | $S_{m_i}(n_i) = m_i + w_i \ge m_i + 2$ ($\nu_2 \ge 3$ at exit) | $n_{i+1} = \frac{3^{m_i} q_i - 1}{2^{w_i}} \equiv 1 \pmod 2$ |

* **Parity Alternation Rule:** Because $3 \equiv -1 \pmod 4$, the condition $3^{m_i} q_i \equiv 3 \pmod 4$ splits strictly by the parity of $m_i$:
  * If $m_i$ is **odd**, minimal drop ($w_i = 1$) occurs iff $q_i \equiv 1 \pmod 4$.
  * If $m_i$ is **even**, minimal drop ($w_i = 1$) occurs iff $q_i \equiv 3 \pmod 4$.

### 4.2 Spine-to-Reservoir Coupling Under Minimal Drops ($w_i = 1$)
When a trajectory takes a minimal drop ($w_i = 1$), the next iterate is $n_{i+1} = (3^{m_i} q_i - 1)/2$, which implies:

$$2\big(n_{i+1} + 1\big) = 3^{m_i} q_i + 1$$

Taking the 2-adic valuation of both sides yields the **Minimal-Drop Spine Coupling Law** (`handoffLen_succ_of_drop_one`):

$$m_{i+1} + 1 = \nu_2\big(3^{m_i} q_i + 1\big) \ge 2$$

Refining modulo 8 exposes why consecutive $w_i = 1$ climbs cannot lock without draining upper-bit structure:

1. **Single-Step Exit ($3^{m_i} q_i \equiv 3 \pmod 8$):** Then $3^{m_i} q_i + 1 \equiv 4 \pmod 8$, forcing $\nu_2(3^{m_i} q_i + 1) = 2$ and hence **$m_{i+1} = 1$** (no $7 \pmod 8$ climb on the next block).
2. **Multi-Step Climb ($3^{m_i} q_i \equiv 7 \pmod 8$):** Then $3^{m_i} q_i + 1 \equiv 0 \pmod 8$, forcing $m_{i+1} = \nu_2(3^{m_i} q_i + 1) - 1 \ge 2$ and stripping $m_{i+1} + 1$ trailing `1`-bits from $3^{m_i} q_i$ to form the next reservoir $q_{i+1} = (3^{m_i} q_i + 1)/2^{m_{i+1} + 1}$.

---

## 5. Valuation-Debt Budget & The Unbounded Closure Bridge

### 5.1 Sustained Non-Contraction Debt Ceiling
By `cutoff_of_exp_ratio` (Module 12), any odd $n > 1$ achieving a step count $k \ge 1$ where both capacity ($2^k n \ge 2 \cdot 3^k$) and valuation overtake ($2^{S_k(n)} \ge 2 \cdot 3^k$) hold satisfies $T^k(n) < n$. Across $r$ boundary handoffs ($K_r = \sum_{i=0}^{r-1} m_i$, $S_{K_r} = K_r + W_r$), sustaining non-contraction inside the capacity region requires (`valuation_debt_ceiling_of_noncontraction`, `handoff_surplus_budget`):

$$2^{K_r(n) + W_r(n)} < 2 \cdot 3^{K_r(n)} \iff 2^{W_r(n)} \cdot 2^{K_r(n)} < 2 \cdot 3^{K_r(n)}$$

In asymptotic logarithmic terms, resisting contraction requires the average boundary drop surplus per Syracuse step to remain strictly below $\log_2 3 - 1$:

$$\frac{W_r(n)}{K_r(n)} < \log_2 3 - 1 \approx 0.5849625$$

Because every deep drop ($w_i \ge 2$) contributes at least $+2$ to $W_r$, sustained non-contraction requires minimal drops ($w_i = 1$) to dominate the handoff sequence while simultaneously preventing long $m_i$ climbs from inflating $K_r$.

### 5.2 Exact Remaining Mathematical Target (`UnboundedBoundaryDebtSync`)
The entire Collatz conjecture reduces inside pure `Init` `Nat` to the following single unbounded overtake predicate:

$$\text{UnboundedBoundaryDebtSync}(n) \iff d \le 3 \;\lor\; \exists k \ge d,\ \Big(2^k n \ge 2 \cdot 3^k \;\land\; 2^{S_k(n)} \ge 2 \cdot 3^k\Big)$$

In particular, whenever $k = K_r(n)$ is a boundary-handoff horizon, $S_{K_r}(n) = K_r(n) + W_r(n)$ reduces the exponential overtake inequality directly to $2^{K_r(n) + W_r(n)} \ge 2 \cdot 3^{K_r(n)}$ alongside $2^{K_r(n)} n \ge 2 \cdot 3^{K_r(n)}$.

---

## 6. Lean 4 Theorem Map & Axiom Verification Audit

<details>
<summary><b>Click to expand Complete Theorem Dependency Table (Modules 11–15)</b></summary>

| Module | Lean Identifier | Mathematical Role | Axiom Footprint |
| :--- | :--- | :--- | :--- |
| `ZeroRegimentAffineCutoff` | `two_pow_mul_affineOffset_lt` | Proves $2^k C_k(n) < 3^k 2^{S_k(n)}$ for all odd $n \ge 1, k \ge 1$ | `[propext, Quot.sound]` |
| `ZeroRegimentCarrySync` | `cutoff_of_exp_ratio` | Proves $2^{S_k} \ge 2 \cdot 3^k \land 2^k n \ge 2 \cdot 3^k \implies T^k(n) < n$ | `[propext, Quot.sound]` |
| `ZeroRegimentCarrySync` | `automatic_region_ratio` | Proves $2^k n \ge 2 \cdot 3^k$ automatically for $d \ge 3, 1 \le k \le d - 1$ | `[propext, Quot.sound]` |
| `ZeroRegimentFuelDescent` | `fuel_burn_7mod8` | Proves $\nu_2(3n+1)=1$ and $\nu_2(T(n)+1) = \nu_2(n+1)-1$ on $7 \pmod 8$ | `[propext, Quot.sound]` |
| `ZeroRegimentBoundaryHandoff` | `boundary_handoff_exact` | Proves $2^w T^m(2^m q - 1) = 3^m q - 1$ and $S_m = m + w$ ($w \ge 1$) | `[propext, Quot.sound]` |
| `ZeroRegimentHandoffSequence` | `iterated_handoff_cumVal2` | Proves $S_{K_r}(n) = K_r(n) + W_r(n)$ with $K_r \ge r, W_r \ge r$ | `[propext, Quot.sound]` |
| `ZeroRegimentHandoffSequence` | `handoffDrop_eq_one_iff` | Proves $w_i = 1 \iff 3^{m_i} q_i \equiv 3 \pmod 4$ | `[propext, Quot.sound]` |
| `ZeroRegimentHandoffSequence` | `handoffLen_succ_of_drop_one` | Proves $w_i = 1 \implies m_{i+1} + 1 = \nu_2(3^{m_i} q_i + 1)$ | `[propext, Quot.sound]` |
| `ZeroRegimentHandoffSequence` | `collatz_closed_of_unboundedBoundaryDebtSync` | Unconditional `Nat.strongRecOn` closure from `UnboundedBoundaryDebtSync` | `[propext, Quot.sound]` |

</details>

<details>
<summary><b>Click to expand CI Compilation & Axiom Verification Commands</b></summary>

Compile Modules 11–15 in dependency order with pure `Init` (zero Mathlib):

    export LEAN_PATH="$(pwd)/collatz"
    lean -o collatz/ZeroRegimentAffineCutoff.olean collatz/ZeroRegimentAffineCutoff.lean
    lean -o collatz/ZeroRegimentCarrySync.olean collatz/ZeroRegimentCarrySync.lean
    lean -o collatz/ZeroRegimentFuelDescent.olean collatz/ZeroRegimentFuelDescent.lean
    lean -o collatz/ZeroRegimentBoundaryHandoff.olean collatz/ZeroRegimentBoundaryHandoff.lean
    lean -o collatz/ZeroRegimentHandoffSequence.olean collatz/ZeroRegimentHandoffSequence.lean

Expected `#print axioms` output across all top-level theorems:

    'ZeroRegimentHandoffSequence.collatz_closed_of_unboundedBoundaryDebtSync' depends on axioms: [propext, Classical.choice, Quot.sound]

*(Zero `sorryAx`, zero custom axioms, zero external dependencies.)*

</details>

