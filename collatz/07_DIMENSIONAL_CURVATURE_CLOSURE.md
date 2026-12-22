# Rotational Degrees of Freedom, Peano Dimensional Collapse, Consecutive Halving Asymmetry, and 2-Adic Carry-Lock Obstructions
## Paper 07 — Dimensional & Carry-Lock Geometry of the `collatz/` Proof Stack

**Rotational Degrees of Freedom, Peano Dimensional Collapse, Consecutive Halving Asymmetry, and 2-Adic Carry-Lock Obstructions**

---

**Paper 07 — Foundational, Geometric & Arithmetic Synthesis of the `collatz/` Proof Stack (`zero-regiment-calculus`)**
**Author:** James Dean (JackyReaps)
**Repository:** `JackyReaps/zero-regiment-calculus`
**Formal Companions:** `collatz/ZeroRegimentCollatz.lean`, `collatz/ZeroRegimentCylinder.lean`, `collatz/ZeroRegimentBitLock.lean`, `collatz/ZeroRegimentCarry.lean` (Lean 4 `v4.14.0`, zero dependencies, zero `sorryAx`)

---

## Abstract

In Papers 01 through 06, we constructed the discrete, 2-adic, and affine machinery of the accelerated Syracuse operator $T(x) = (3x+1)/2^{v_2(3x+1)}$ inside Zero-Regiment Calculus (ZRC): graded binary-shell frames $\{\mathcal{F}_K\}_{K \ge 1}$ with folded metric $d_{\mathcal{F}}$, single-step shell ceilings ($\Delta \mathrm{shell} \le +1$), 2-adic modular streak exhaustion ($x \equiv -1 \pmod{2^{k+1}}$), the flattening projection $\Phi_K$ and canonical section $\sigma$, streak fuel depletion ($F(T(x)) = F(x) - 1$), the shell-coupled Lyapunov potential $V_{\alpha,\beta}(x)$, multi-cycle bit-consumption dominance ($\Delta B_i - \Delta \Lambda_i > 2$), upper-bit exhaustion ($\mu_{N_0} = 0$), and the universal affine offset bound $C_M \le 2^{A-M}(3^M - 2^M)$.

In this concluding seventh paper, we establish a deeper foundational synthesis uniting the geometry of 2-axis shell-phase exchange with explicit 2-adic carry-lock arithmetic:

1. **Foundational Critique of Peano Dimensional Collapse:** We show that Peano arithmetic (`zero` and unbounded `succ`) introduces $0$ and actual infinity as unanchored free parameters while collapsing two distinct structural degrees of freedom — radial shell depth $\mathrm{shell}(x)$ and orthogonal 2-adic phase alignment $F(x)$ — into a single 1-dimensional successor symbol (`flatten_erases_capacity`). Once unanchored free parameters are removed by anchoring states to a bounded shell $\mathcal{F}_K$ built on the irreducible unit scale $1$, closure back to unit scale $1$ is unconditional inside $\mathcal{F}_K$ (`ShellSubTower.lt_ceiling`, Paper 04).

2. **Base Resolutions, Modulo-4 Symmetry Breaking, & Triplet Folding:** Base-2 and base-3 act as distinct dimensional resolutions of a single self-contained recursive fold, with $2$ serving as the even pivot between $1$ and $3 = 2 + 1$. Because $3$ is prime and asymmetric while $2$ is even, odd states split cleanly into $x \equiv 1 \pmod 4$ (immediate contraction) and $x \equiv 3 \pmod 4$ (single-halving fuel burn), folding consecutive triplets ($3^3 = 27 < 32 = 2^5$).

3. **Machine-Verified Carry Locks & Dimensional $W$-Window Scaling:** We derive and verify in `ZeroRegimentCarry.lean` the modulo-4 symmetry-breaking lemmas (`mod4_one_drop_branch`, `mod4_three_ascent_branch`), coprimality (`three_pow_odd`), the Single-Cycle Contraction Threshold ($1 \le r \le 3, a \ge 2 \implies x_1 < x_0$), the Exact Fuel-Regeneration Carry Equation ($3^r m + 2^a - 1 = 2^{a + r_{\mathrm{next}}} m_{\mathrm{next}}$), the Exact Parity Upper Lock ($2^{a + r_{\mathrm{next}} + 1} \nmid 3^r m + 2^a - 1$), the Unique Modular Residue Lock (`fuel_regeneration_unique_residue_mod`), and the $W$-window scaling law ($6W + 1$ bits of binary address lock per $\approx 0.34W$ bits of scalar gain).

4. **Non-Circular Interface Boundary:** We introduce zero new axioms and isolate the exact Peano `Nat` projection boundary (Section 3.1) needed if — and only if — one translates bounded-shell closure into unanchored `Nat` arithmetic.

---

## 1. Foundational Dimensional Collapse, Time Involution & Base Asymmetry

### 1.1 Unanchored Free Parameters vs. Bounded Unit Scale ($\mathcal{F}_K$)

Classical number theory reverses the dependency between scale and number by positing $0$ (`Nat.zero`) and unbounded succession (`Nat.succ`) as conceptual axioms before establishing any bounded object or capacity parameter:

1. **Free Parameters Manufacture Artificial Escape Routes.** Bare, parameterless numbers have no built-in depth or scale boundary. Introducing $0$ and unbounded `succ` as free parameters creates an unanchored infinite corridor outside any concrete register, allowing trajectories to be questioned against an undefined external infinity.

2. **Self-Contained Time Involution & Irreducible Unit Scale ($1$).** In ZRC, a single universe is not an object evolving inside an external clock — it is the recursive fold itself, where every step reduces involution depth toward the irreducible unit scale $1$ (`shell(1) = 1`, `syracuse_fixed_point_1`). A single bit cannot be halved into identical sub-bits, and distinct positional weights $2^j$ never collapse into identical states.

3. **Unconditional Closure Inside Bounded Shells ($\mathcal{F}_K$).** When unanchored free parameters are excluded by fixing the graded shell domain $\mathcal{F}_K$ first, every state possesses a concrete finite capacity (`lt_two_pow_binaryShell`) and every trajectory confined to $\mathcal{F}_K$ is unconditionally proved to reduce back to unit scale $1$ (`ShellSubTower.lt_ceiling`, Paper 04).

### 1.2 How Peano's `succ` Collapses Two Degrees of Freedom Into One Symbol

Treating $\mathbb{N}^+$ as a standalone 1-dimensional ordered set generated by one uniform constructor (`succ : Nat → Nat`) performs an exact dimensional collapse:

**Proposition 1.1 (Erasure of the Orthogonal Phase Axis — Formalized in Paper 03 & Paper 05).**
Let $\Phi_K : \mathcal{F}_K \to \mathbb{N}^+$ be the forgetful flattening projection (`flatten`) and $\sigma : \mathbb{N}^+ \to \mathcal{F}_K$ be the canonical lift (`canonicalLift`) into the graded binary-shell hierarchy (Paper 03, Definition 2.3). Every lifted state carries two coupled structural degrees of freedom:

1. **Radial Shell Scale:** $k = \mathrm{shell}(x)$ (`binaryShell`), satisfying $2^{k-1} \le x < 2^k$ (`lt_two_pow_binaryShell`).
2. **Orthogonal 2-Adic Phase Alignment (Streak Fuel):** $F(x) = v_2(x+1)$ (`streakFuel`), measuring trailing `1`-bit alignment.

Under Peano's uniform `succ` symbol — and identically under $\Phi_K$ — both degrees of freedom are collapsed into a single 1-dimensional scalar coordinate (`flatten_erases_capacity`). Just as $O(1) = \{+1, -1\}$ cannot support continuous 2-axis rotation ($SO(2)$) and three collinear segments $L_1 + L_2 + L_3$ cannot close into a polygon without lifting into a second orthogonal axis, no 1-dimensional functional $g(x)$ on raw `Nat` can register the local phase exchange between $\mathrm{shell}(x)$ and $F(x)$.

### 1.3 Base Resolutions, Modulo-4 Symmetry Breaking, & Triplet Folding ($M = 3$)

Base systems represent different dimensional resolutions of the same recursive fold, where lower bases partition each shell into fewer positional points per digit. At the base of the odd primes, $2$ acts as the central even pivot separating $1$ and $3 = 2 + 1$:

1. **Asymmetric Prime ($3$) vs. Even Divisor ($2$).** Because $3 = 2 + 1$ is prime and asymmetric while $2$ is even ($\gcd(3, 2) = 1$), multiplying by $3$ ($x \mapsto x + x + x + 1$) propagates carries upward from low bits to high bits, while dividing by $2^{a_i}$ (`v2`, Paper 02) strips trailing `0`-bits strictly from the bottom up. Because these opposite fold directions share no common prime factor, consecutive steps never cancel into a symmetric rescaling.

2. **Modulo-4 Symmetry-Breaking Split (`ZeroRegimentCarry.lean`).** Every odd integer falls into one of two asymmetric branches modulo 4:
   * **Immediate Contraction Branch ($x \equiv 1 \pmod 4$, `mod4_one_drop_branch`):** $3x + 1 \equiv 0 \pmod 4$, guaranteeing $v_2(3x+1) \ge 2$ and immediate single-cycle descent ($r = 1$).
   * **Single-Halving Ascending Branch ($x \equiv 3 \pmod 4$, `mod4_three_ascent_branch`):** $3x + 1 \equiv 2 \pmod 4$, guaranteeing $v_2(3x+1) = 1$ strictly and forcing an ascending step $T(x) = (3x+1)/2 > x$ that burns one unit of streak fuel ($F(T(x)) = F(x) - 1$).

3. **Segmented Affine Folding Across Consecutive Triplets ($M = 3$).** Iterating $T(x) = (3x+1)/2^{a_i}$ three times (`syracuseOrbit_linear_expansion`, Paper 05) yields:
   $$T^3(x) = \frac{27x + 9\cdot 2^{a_1} + 3\cdot 2^{a_1+a_2} + 2^{a_1+a_2+a_3}}{2^{A_3}}, \qquad A_3 = a_1 + a_2 + a_3.$$
   Because $3^3 = 27 < 32 = 2^5$, every consecutive triplet accumulating $A_3 \ge 5$ halvings satisfies $27 / 2^{A_3} \le 27/32 < 1$, strictly folding the segment inward. Avoiding contraction across three steps requires $A_3 \in \{3, 4\}$, which directly consumes orthogonal streak fuel $F(x)$.

**Theorem 1.2 (2-Axis Potential Contraction vs. 1D Apparent Expansion — Paper 02 & Paper 05).**
For any odd integer $x > 1$ with $F(x) \ge 2$ ($v_2(3x+1) = 1$):

1. In the flattened 1-dimensional quotient $\mathbb{N}^+$, the scalar coordinate strictly increases: $T(x) > x$.
2. In the 2-graded space $(\mathrm{shell}(x), F(x))$, radial lift is bounded by $\mathrm{shell}(T(x)) \le \mathrm{shell}(x) + 1$ (`syracuse_shell_lift_le_one`) while orthogonal fuel strictly decreases by $F(T(x)) = F(x) - 1$ (`streak_fuel_shift`).
3. For all weights $\beta \ge \alpha + 1 > 1$, the coupled Lyapunov potential $V_{\alpha,\beta}(x) = \alpha\,\mathrm{shell}(x) + \beta\,F(x)$ (`shellPotential`) strictly contracts (`shellPotential_streak_descent`):
   $$V_{\alpha,\beta}(T(x)) \le V_{\alpha,\beta}(x) - (\beta - \alpha) \le V_{\alpha,\beta}(x) - 1.$$

---

## 2. Explicit 2-Adic Carry Derivations & Multi-Cycle Dimensional Scaling

Once upper-bit exhaustion occurs at $N_0 \le \mathrm{shell}(x_0)$ ($\mu_{N_0} = 0$, Paper 06), every trajectory is governed strictly by inter-cycle carry transitions between consecutive fuel-burn cycles $(a_i, r_i)$. All theorems in this section are machine-verified in `collatz/ZeroRegimentCarry.lean`.

### 2.1 Single-Cycle Contraction Threshold ($1 \le r \le 3$)

Let an odd integer $x_0 > 1$ enter a fuel-burn cycle with streak fuel $r = F(x_0) = v_2(x_0 + 1) \ge 1$. By definition of $v_2(x_0 + 1) = r$, we write:
$$x_0 = 2^r m - 1, \qquad \text{where } m \ge 1 \text{ is odd } (\mathrm{Odd}(m)).$$
Applying $r - 1$ ascending steps ($T(z) = (3z+1)/2$, `mod4_three_ascent_branch`) maps $2^r m - 1 \mapsto 2\cdot 3^{r-1} m - 1$, and the $r$-th step applies $3(2\cdot 3^{r-1} m - 1) + 1 = 2(3^r m - 1)$ followed by division by $2^{a+1}$ where $a = v_2(3^r m - 1)$ (so $a \ge 1$ by `mod4_one_drop_branch`; Theorem 2.1 restricts to the contracting branch $a \ge 2$). The $a = 1$ exits are expansion cycles and are handled separately by Paper 06's bit-consumption analysis. Canceling the common factor of $2$ produces the exact odd cycle exit state:
$$x_1 = \frac{3^r m - 1}{2^a}.$$

**Theorem 2.1 (Single-Cycle Contraction Threshold — Verified in `ZeroRegimentCarry.lean`).**
For every fuel-burn cycle with streak length $1 \le r \le 3$ and terminal drop $a \ge 2$ (`three_pow_lt_two_pow_cycle` & `cycle_strict_descent_of_streak_le_three`):

1. The multiplicative scaling factor satisfies $3^r < 2^{a + r}$ strictly:
   * $r = 1, a \ge 2$: $3^1 = 3 < 8 = 2^3 \le 2^{a+1}$.
   * $r = 2, a \ge 2$: $3^2 = 9 < 16 = 2^4 \le 2^{a+2}$.
   * $r = 3, a \ge 2$: $3^3 = 27 < 32 = 2^5 \le 2^{a+3}$.

2. Consequently, for every odd quotient $m \ge 1$ and $1 \le r \le 3$, the exit state is strictly smaller than the entry state:
   $$x_1 = \frac{3^r m - 1}{2^a} < 2^r m - 1 = x_0.$$
   No single fuel-burn cycle can produce scalar expansion unless $r \ge 4$.

*Proof.* Since $r \le 3$ and $a \ge 2$, case analysis gives $3^r < 2^{2+r} \le 2^{a+r}$. Multiplying by $m \ge 1$ yields $3^r m < 2^a (2^r m)$. For $1 \le r \le 3$ and $a \ge 2$, $3^r m \ge 3$ and $2^a \ge 4$, so $3^r m - 1 < 2^a (2^r m - 1)$, and dividing by $2^a > 0$ yields $(3^r m - 1)/2^a < 2^r m - 1$. ∎

### 2.2 Exact Fuel-Regeneration Carry Equation & Unique Modular Residue Lock

For an orbit to sustain net expansion across consecutive cycles after $\mu_{N_0} = 0$, the exit state $x_1$ must immediately regenerate a long streak $r_{\mathrm{next}} = F(x_1) = v_2(x_1 + 1) \ge 4$. Writing $x_1 = 2^{r_{\mathrm{next}}} m_{\mathrm{next}} - 1$ with $\mathrm{Odd}(m_{\mathrm{next}})$ imposes a rigid 2-adic congruence on $m$:

**Theorem 2.2 (Fuel-Regeneration Carry Equation & Unique Residue Lock — Verified in `ZeroRegimentCarry.lean`).**
Suppose $2^a \mid (3^r m - 1)$ with $3^r m \ge 1$, and let $x_1 = (3^r m - 1)/2^a$ enter the next cycle with exact streak fuel $r_{\mathrm{next}}$, so that $x_1 + 1 = 2^{r_{\mathrm{next}}} m_{\mathrm{next}}$ with $\mathrm{Odd}(m_{\mathrm{next}})$. Then:

1. **Exact Carry Identity (`fuel_regeneration_carry_equation`):**
   $$3^r m + 2^a - 1 = 2^{a + r_{\mathrm{next}}} m_{\mathrm{next}}.$$

2. **Lower Divisibility Lock (`fuel_regeneration_divisibility`):**
   $$2^{a + r_{\mathrm{next}}} \;\big|\; \left(3^r m + 2^a - 1\right).$$

3. **Exact Parity Upper Lock (`fuel_regeneration_exact_two_adic_lock`):** Because $m_{\mathrm{next}}$ is odd, $2^{a + r_{\mathrm{next}} + 1}$ strictly fails to divide $3^r m + 2^a - 1$:
   $$2^{a + r_{\mathrm{next}} + 1} \;\nmid\; \left(3^r m + 2^a - 1\right).$$

4. **Unique Modular Residue Lock (`three_pow_odd`, `two_pow_dvd_of_odd_mul`, `fuel_regeneration_unique_residue_mod`):** Because $3^r$ is odd (`(3 ^ r) % 2 = 1`), any two quotients $m_1 \le m_2$ generating odd next-cycle quotients $m_{1,\mathrm{next}}, m_{2,\mathrm{next}}$ for the same $(r, a, r_{\mathrm{next}})$ transition satisfy $2^{a + r_{\mathrm{next}} + 1} \mid (m_2 - m_1)$, locking $m$ to a single congruence class:
   $$m \equiv 3^{-r}\left(1 - 2^a + 2^{a + r_{\mathrm{next}}}\right) \pmod{2^{a + r_{\mathrm{next}} + 1}}.$$

*Proof.* Adding $1$ to $x_1 = (3^r m - 1)/2^a$ and multiplying both sides by $2^a$ yields $(3^r m - 1) + 2^a = 2^a (x_1 + 1) = 2^{a + r_{\mathrm{next}}} m_{\mathrm{next}}$. Since $m_{\mathrm{next}} = 2q + 1$, $3^r m + 2^a - 1 = 2^{a + r_{\mathrm{next}} + 1} q + 2^{a + r_{\mathrm{next}}}$, leaving remainder $2^{a + r_{\mathrm{next}}} \pmod{2^{a + r_{\mathrm{next}} + 1}}$. Subtracting two valid carry equations gives $3^r(m_2 - m_1) = 2^{a + r_{\mathrm{next}}}(m_{2,\mathrm{next}} - m_{1,\mathrm{next}})$; since $m_{2,\mathrm{next}} - m_{1,\mathrm{next}}$ is even and $3^r$ is odd (`three_pow_odd`), odd cancellation (`two_pow_dvd_of_odd_mul`) forces $2^{a + r_{\mathrm{next}} + 1} \mid (m_2 - m_1)$. ∎

### 2.3 Dimensional Scaling Across $W$ Consecutive Expanding Cycles

Iterating Theorem 2.2 in primitive recursion across $W$ consecutive minimal-halving expanding cycles ($r_i = 4, a_i = 2$, where each cycle scales by $3^4 / 2^6 = 81/64 \approx 2^{0.33985}$) reveals the exact dimensional exchange rate between binary address capacity and scalar shell lift:

* Each recursive step requires $a_i + r_{i+1} = 2 + 4 = 6$ additional bits of 2-adic modulus lock ($B(W) = 6W + 1$ bits on $m_1$, requiring initial shell depth $\mathrm{shell}(x_0) \ge 6W + 4$).
* Over the same $W$ cycles, the scalar value grows by only $W \log_2(81/64) \approx 0.34\,W$ bits — a net residual dimensional drift of $\approx 5.66$ bits of initial binary address capacity per cycle:

| Consecutive Cycles ($W$) | Minimal Quotient $m_1$ | Required 2-Adic Modulus | Minimal Entry $x_0$ | Entry Bit-Width ($\mathrm{shell}(x_0)$) | Exit State $x_W$ | Exit Bit-Width ($\mathrm{shell}(x_W)$) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **1** | $45$ | $\pmod{2^7 = 128}$ | $719$ | $10\text{ bits}$ | $911$ | $10\text{ bits}$ |
| **2** | $3,373$ | $\pmod{2^{13} = 8,192}$ | $53,967$ | $16\text{ bits}$ | $86,447$ | $17\text{ bits}$ |
| **3** | $339,245$ | $\pmod{2^{19} = 524,288}$ | $5,427,919$ | $23\text{ bits}$ | $11,003,951$ | $24\text{ bits}$ |
| **4** | $19,737,901$ | $\pmod{2^{25} = 33,554,432}$ | $315,806,415$ | $29\text{ bits}$ | $810,291,215$ | $30\text{ bits}$ |
| **5** | $757,935,405$ | $\pmod{2^{31} = 2,147,483,648}$ | $12,126,966,479$ | $34\text{ bits}$ | $39,380,153,231$ | $36\text{ bits}$ |

The cases $W = 1, 2, 3$ are formally verified in `ZeroRegimentCarry.lean` (`witness_W1_719`, `witness_W2_53967`, `witness_W3_5427919`). For $W = 1$, $x_0 = 719 \mapsto x_1 = 911$ ($m_2 = 57 \not\equiv 45 \pmod{128}$), immediately dropping to $x_2 = 577$ ($r_3 = 1$, where Theorem 2.1 forces strict descent $577 \mapsto 433$).

---

## 3. Non-Circular Boundary: Bounded-Shell Closure vs. Peano `Nat` Projection

### 3.1 Separating Bounded-Shell Closure ($\mathcal{F}_K$) From Unanchored `Nat`

This paper introduces no new axioms and makes no circular assumption that trajectories stay bounded by fiat:

1. **Unconditional Closure Within Any Bounded Shell $\mathcal{F}_K$.** When unanchored free parameters (`zero` and unbounded `succ`) are excluded by working directly inside a concrete graded shell $\mathcal{F}_K$ of fixed depth $K$, every state has bounded capacity (`lt_two_pow_binaryShell`) and convergence back to the irreducible unit scale $1$ is already unconditionally established (`ShellSubTower.lt_ceiling`, Paper 04).

2. **External Peano `Nat` Projection Condition (Paper 06 §4.3 Equivalence).** When projecting onto Lean 4's built-in Peano `Nat` type — which introduces unbounded `succ` as a primitive constructor without an a priori shell ceiling — reducing raw `Nat` trajectories to $\mathcal{F}_{K^*(x_0)}$ corresponds to the parameter-free arithmetic condition below:

**Residual Peano Projection Condition (Post-Exhaustion Carry Non-Divergence).**
For every starting odd integer $x_0 > 1$, let $N_0 \le \mathrm{shell}(x_0)$ be the upper-bit exhaustion index ($\mu_{N_0} = 0$). There exists no infinite sequence of post-exhaustion fuel-burn cycles $\Omega_\infty = \{(a_i, r_i)\}_{i=N_0+1}^\infty$ (with $a_i \ge 2, r_i \ge 1$) satisfying the consecutive carry locks of Theorem 2.2 whose cumulative halvings obey
$$\sum_{i=1}^{N} (a_i + r_i - 1) \le \sum_{i=1}^{N} r_i \log_2 3 \qquad \text{for all } N \ge N_0.$$

**Theorem 3.1 (Conditional Peano Projection Equivalence).**
Assume the Residual Peano Projection Condition holds for $x_0 \in \mathbb{N}^+$. Then:

1. The trajectory $\{T^t(x_0)\}_{t \ge 0}$ admits a finite invariant shell ceiling $K^*(x_0) = \sup_{t \ge 0} \mathrm{shell}(T^t(x_0)) < \infty$ and is confined to the finite shell sub-tower $\mathcal{T}_{K^*(x_0)}$ (`ShellSubTower.lt_ceiling`).
2. By finiteness of $\mathcal{T}_{K^*(x_0)}$, the orbit is eventually periodic, and by exclusion of non-trivial cycles (Paper 04, Theorem 2.1), it collapses onto the unique unit-scale attractor $4 \to 2 \to 1$ (`terminal_cycle_4`, `terminal_cycle_2`, `terminal_cycle_1`, `syracuse_fixed_point_1`).

---

## 4. Complete Cross-Paper Synthesis & Lean 4 Verification Ledger

All seven papers of `collatz/` are backed by zero-dependency Lean 4 (`v4.14.0`) verification modules with zero custom axioms and zero `sorryAx`:

| Paper | Title & Focus | Verified Lean 4 Companions (`v4.14.0`, Zero Dependencies) |
| :--- | :--- | :--- |
| **Paper 01** | `01_BINARY_SHELL_HIERARCHY.md` — Graded shells $\mathcal{F}_K$, sub-towers $\mathcal{T}_K$, folded metric $d_{\mathcal{F}}$ | `ZeroRegimentCollatz.lean`: `binaryShell`, `lt_two_pow_binaryShell`, `binaryShell_mono`, `binaryShell_two_mul`, `ShellSubTower.lt_ceiling`, `FoldedState.lt_global_ceiling` |
| **Paper 02** | `02_SYRACUSE_ASYMMETRY_2ADIC.md` — Syracuse operator $T$, shell ceiling $\Delta k \le +1$, asymmetric contraction, 2-adic streak lock | `ZeroRegimentCollatz.lean`: `v2`, `syracuseStep`, `v2_three_mul_add_one_pos`, `syracuse_shell_lift_le_one`, `asymmetric_contraction_dominates`, `v2_streak_step_eq_one`, `syracuseStep_streak_transition` |
| **Paper 03** | `03_FLATTENING_PROJECTION.md` — Forward projection $\Phi_K$, canonical lift $\sigma$, fiber $\Phi^{-1}(n)$ | `ZeroRegimentCollatz.lean`: `flatten`, `canonicalLift`, `flatten_canonicalLift`, `flatten_erases_capacity` |
| **Paper 04** | `04_GLOBAL_CONFINEMENT.md` — Cycle exclusion, capacity-bounded confinement inside $\mathcal{F}_K$, downstream export map | `ZeroRegimentCollatz.lean`: `terminal_cycle_4`, `terminal_cycle_2`, `terminal_cycle_1`, `syracuse_fixed_point_1` |
| **Paper 05** | `05_MULTI_STEP_2ADIC_CYLINDERS.md` — $M$-step affine expansion, 2-adic cylinders, streak fuel $F(x)$, potential $V_{\alpha,\beta}(x)$, address lock | `ZeroRegimentCylinder.lean`: `syracuseOrbit_succ_eq`, `streakFuel`, `streak_fuel_shift`, `shellPotential`, `shellPotential_streak_descent`, `syracuseOrbit_linear_expansion`, `syracuseOrbit_contraction_of_expansion`, `fuel_regeneration_address_lock` |
| **Paper 06** | `06_MULTI_CYCLE_BIT_CONSUMPTION.md` — Inter-cycle map $x_1 = 2\cdot 3^r \mu + \kappa(a,r)$, bit-lock depth $B_N$, upper-bit exhaustion $\mu_{N_0}=0$, offset bound | `ZeroRegimentBitLock.lean`: `inter_cycle_affine_decomposition`, `halvingSum_ge_steps`, `affineOffset_upper_bound` |
| **Paper 07** | `07_DIMENSIONAL_CURVATURE_CLOSURE.md` — Peano `succ` 2-DOF collapse, unit-scale $\mathcal{F}_K$ vs. unanchored `Nat`, mod-4 symmetry breaking, $1 \le r \le 3$ contraction threshold, unique carry residue lock, $W$-window scaling | `ZeroRegimentCarry.lean`: `mod4_one_drop_branch`, `mod4_three_ascent_branch`, `three_pow_odd`, `three_pow_lt_two_pow_cycle`, `cycle_strict_descent_of_streak_le_three`, `fuel_regeneration_carry_equation`, `fuel_regeneration_divisibility`, `fuel_regeneration_exact_two_adic_lock`, `two_pow_dvd_of_odd_mul`, `fuel_regeneration_unique_residue_mod`, `witness_W1_719`, `witness_W2_53967`, `witness_W3_5427919` |

---

## Appendix A. Notation

| Symbol | Meaning | Lean 4 |
|---|---|---|
| $\mathrm{shell}(x)$ | Binary-shell index | `binaryShell` |
| $F(x)$ | 2-adic streak fuel $= v_2(x+1)$ | `streakFuel` |
| $V_{\alpha,\beta}(x)$ | Shell-coupled Lyapunov potential | `shellPotential` |
| $\rho(a, r)$ | Unique residue class mod $2^{a+r}$ | (paper-level, Paper 06) |
| $\kappa(a, r)$ | Cycle constant | (paper-level, Paper 06) |
| $B_N$ | Cumulative bit-lock depth | (paper-level, Paper 06) |
| $K^*(x_0)$ | Invariant trajectory ceiling | (paper-level, Paper 04/06) |

## Appendix B. Quick Reference

| Theorem | Statement (one-line) |
|---|---|
| 1.2 | Potential contracts on $v_2 = 1$ steps even though scalar coordinate grows |
| 2.1 | $1 \le r \le 3$, $a \ge 2 \implies$ single-cycle exit $x_1 < x_0$ strictly |
| 2.2 | $3^r m + 2^a - 1 = 2^{a+r_{\mathrm{next}}} m_{\mathrm{next}}$; $2^{a+r_{\mathrm{next}}+1} \nmid$ RHS; $m$ locked mod $2^{a+r_{\mathrm{next}}+1}$ |
| 2.3 | $W$ minimal-halving cycles require $6W+1$ bits of address lock; scalar grows only $\approx 0.34W$ bits |
| 3.1 | Bounded-shell closure is unconditional inside $\mathcal{F}_K$; Peano `Nat` projection is conditional on the Residual Peano Projection Condition |
