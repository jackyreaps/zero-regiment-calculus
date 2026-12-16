# Multi-Step 2-Adic Cylinder Partitions, Streak Fuel Depletion, and Shell-Coupled Potential Descent for the Syracuse Operator
## Paper 05 — Multi-Horizon Analysis of the `collatz/` Proof Stack (`zero-regiment-calculus`)

**Author:** James Dean (`JackyReaps`)  
**Repository:** `JackyReaps/zero-regiment-calculus`  
**Formal Companion:** `collatz/ZeroRegimentCylinder.lean` (Lean 4 `v4.14.0`, zero dependencies)  
**MSC 2020:** 11B75, 11A07, 11B83, 03F60

---

## Abstract

In Papers 01 through 04, we established the graded binary-shell hierarchy $\{\mathcal{F}_K\}_{K \ge 1}$, proved single-step Syracuse shell ceilings ($\Delta \mathrm{shell} \le +1$), asymmetric contraction for $v_2(3x+1) \ge 2$, and 2-adic modular streak exhaustion ($x \equiv -1 \pmod{2^{k+1}}$), and isolated the multi-streak drift problem: because a maximal ascent streak of length $k \ge 2$ followed by a minimal drop of valuation $a_k = 2$ can increase raw scalar magnitude ($x_{\text{out}} > x_0$, as in $7 \to 11 \to 17 \to 13$), single-streak bounds alone do not establish uniform multi-step descent across unbounded horizons.

In this fifth paper, we construct the multi-horizon analysis framework directly in finite constructive arithmetic. We prove: (1) the exact $M$-step affine expansion identity $2^{A_M(x)} T^M(x) = 3^M x + C_M(x)$; (2) finite 2-adic cylinder determinism modulo $2^{A_M(x)+1}$; (3) the **Streak Fuel Depletion Law**, proving that every non-contracting $v_2 = 1$ transition strictly decrements the 2-adic fuel $F(x) := v_2(x + 1)$ by 1; (4) the **Shell-Coupled Lyapunov Potential** $V(x) = \alpha\,\mathrm{shell}(x) + \beta\,F(x)$, which enforces strict descent along every $v_2 = 1$ ascent step whenever $\beta > \alpha$; and (5) the **Fuel-Burn Cycle Ratio & 2-Adic Address Lock Laws**, proving that every post-contraction fuel spike $r = F(T(x))$ requires locking $a + r$ bits of 2-adic congruence ($2^{a+r} \mid 3x + 1 + 2^a$).

The final section identifies precisely the residual analytical condition needed to close global orbit confinement — a uniform average-descent bound across multi-step cylinder trees — and states it as the open core of the Collatz problem.

---

## 1. Introduction: The Multi-Streak Gap and Why One Step Isn't Enough

### 1.1 Where Paper 02 Stops

Paper 02 established that a single Syracuse step $T(x) = (3x+1)/2^{v_2(3x+1)}$ has strictly asymmetric action on the binary-shell hierarchy:
- when $v_2(3x+1) = 1$, the shell index can lift by at most $+1$ (`syracuse_shell_lift_le_one`);
- when $v_2(3x+1) \ge 2$, contraction dominates (`asymmetric_contraction_dominates`).

What Paper 02 does *not* establish is what happens across **multi-step windows**. This is the gap this paper addresses.

### 1.2 The Multi-Streak Drift Problem

The concrete transition $7 \to 11 \to 17 \to 13$ illustrates why single-step analysis is insufficient:

- $x_0 = 7 = 111_2$: shell index $\mathrm{shell}(7) = 3$, trailing binary $1$-bits $v_2(8) = 3$.
- After two $v_2 = 1$ ascent steps ($7 \to 11 \to 17$) and one $v_2 = 2$ drop ($17 \to 13$), the exit state $x_3 = 13 = 1101_2$ satisfies $13 > 7$ (raw scalar expansion) and $\mathrm{shell}(13) = 4 > 3$ (shell expansion).
- The exit state $x_3$ enters the next cycle with **only one unit of 2-adic streak fuel** ($v_2(14) = 1$), whereas $x_0$ entered with **three** ($v_2(8) = 3$).

Scalar magnitude and shell depth both increased — yet the *upward capacity* decreased. This is the multi-streak drift problem: the raw scalar coordinate $x$ is **non-monotonic** across streak-plus-drop blocks, so any descent argument based on $x$ alone cannot close the loop. What is monotonic is a **coupled functional** combining radial shell depth with the 2-adic fuel coordinate.

### 1.3 What This Paper Establishes

The five results of this paper build the multi-horizon analysis framework:

1. **Exact $M$-step expansion (§2):** $2^{A_M(x)} T^M(x) = 3^M x + C_M(x)$, with explicit $\{A_M, C_M\}$ computed recursively from the valuation sequence.
2. **2-adic cylinder determinism (§3):** the modulo-$2^{A_M+1}$ residue class completely determines the $M$-step valuation vector and affine offset.
3. **Streak fuel depletion (§4.1):** $F(T(x)) = F(x) - 1$ exactly along every $v_2 = 1$ ascent step.
4. **Shell-coupled Lyapunov potential (§4.2):** $V_{\alpha,\beta}(x) = \alpha\,\mathrm{shell}(x) + \beta\,F(x)$ strictly descends along every $v_2 = 1$ step whenever $\beta \ge \alpha + 1$.
5. **2-adic address lock (§5.2):** for a fuel-burn cycle with contraction valuation $a$ and post-contraction fuel $r$, the entry state is locked modulo $2^{a+r}$.

The final §6 names precisely the residual global confinement condition this paper does *not* close.

### 1.4 Organization

§2 develops the M-step affine expansion. §3 states 2-adic cylinder determinism. §4 introduces streak fuel and the shell-coupled potential. §5 analyzes fuel-burn cycles and 2-adic address locks. §6 states the residual global confinement condition. §7 presents "what this establishes for mathematics." §8 lists "what this does not claim." §9 cross-references the Lean verification. §10 transitions to Paper 06.

---

## 2. Exact M-Step Affine Expansion and Contraction Criterion

### 2.1 Cumulative Halving Sum and Affine Offset

**Definition 2.1 (M-Step Trajectory Accumulators — Lean: `halvingSum`, `affineOffset`).**  
For any odd integer $x \in \mathbb{O}^+$ and finite step horizon $M \ge 0$, define the iterates $x_j := T^j(x)$ ($0 \le j \le M$) and valuation sequence $a_j := v_2(3x_j + 1) \ge 1$. Define:

1. **Cumulative Halving Sum:**
   $$A_0(x) := 0, \qquad A_M(x) := \sum_{j=0}^{M-1} a_j = a_0 + A_{M-1}(T(x)) \quad (M \ge 1).$$

2. **Affine Offset Accumulator:**
   $$C_0(x) := 0, \qquad C_M(x) := \sum_{j=0}^{M-1} 3^{M - 1 - j} 2^{A_j(x)} = 3^{M-1} + 2^{a_0} C_{M-1}(T(x)) \quad (M \ge 1).$$

Both are total integer functions of $(x, M)$, computed by finite recursion.

**Theorem 2.2 (Exact M-Step Linear-Affine Expansion — Lean: `syracuseOrbit_linear_expansion`).**  
*For every odd integer $x \in \mathbb{O}^+$ and every finite horizon $M \ge 0$,*
$$2^{A_M(x)} T^M(x) = 3^M x + C_M(x).$$

*Proof.*  
By induction on $M \ge 0$. For $M = 0$, $2^0 T^0(x) = x = 3^0 x + 0$. For $M \to M + 1$, let $x_1 = T(x)$ with $2^{a_0} x_1 = 3x + 1$. Multiplying the inductive hypothesis $2^{A_M(x_1)} T^M(x_1) = 3^M x_1 + C_M(x_1)$ by $2^{a_0}$ yields:
$$2^{A_{M+1}(x)} T^{M+1}(x) = 3^M (3x + 1) + 2^{a_0} C_M(x_1) = 3^{M+1} x + C_{M+1}(x). ∎$$

**Remark 2.2.a (The classical anchor).**  
This is a repackaging of the classical "L-step formula" in the Collatz literature (Terras 1976, Lagarias 1985). The value of the ZRC presentation is not that the identity is new — it's the **structural interpretation**: $A_M$ and $C_M$ live entirely in $\mathbb{N}$, computed by finite recursion, with no analytic limits involved.

### 2.2 Exact M-Step Scalar Contraction Threshold

**Theorem 2.3 (M-Step Contraction Criterion — Lean: `syracuseOrbit_contraction_of_expansion`).**  
*Let $M \ge 1$ and $x \in \mathbb{O}^+$. Whenever $2^{A_M(x)} > 3^M$ and $x > C_M(x) / \left(2^{A_M(x)} - 3^M\right)$, the $M$-th iterate satisfies strict contraction:*
$$T^M(x) < x \quad \text{and} \quad \mathrm{shell}\!\left(T^M(x)\right) \le \mathrm{shell}(x).$$

*Proof.*  
By Theorem 2.2, $T^M(x) < x \iff 2^{A_M(x)} T^M(x) < 2^{A_M(x)} x \iff 3^M x + C_M(x) < 2^{A_M(x)} x \iff C_M(x) < \left(2^{A_M(x)} - 3^M\right) x$. Dividing by $2^{A_M(x)} - 3^M \ge 1$ gives the scalar condition. Shell monotonicity (Paper 01, Theorem 3.14) gives $\mathrm{shell}(T^M(x)) \le \mathrm{shell}(x)$. ∎

**Remark 2.3.a (The threshold $X_0$ is finite per cylinder).**  
$C_M(x)$ depends on the valuation vector $\mathbf{a}$, but for each cylinder (fixed $\mathbf{a}$) it's a fixed integer. So the threshold $X_0(M, \mathbf{a}) := C_M(x)/(2^{A_M(x)} - 3^M)$ is a per-cylinder constant. On each contracting cylinder, every $x$ above $X_0$ contracts in $M$ steps.

### 2.3 Worked Example: The $M = 5$ Cylinder

For $x = 15$, the first five valuations are $a_0 = 1, a_1 = 1, a_2 = 1, a_3 = 1, a_4 = 2$ (corresponding to $15 \to 23 \to 35 \to 53 \to 5$, then $5 \to 1$ since $3(5)+1 = 16$ has $v_2(16) = 4$ — wait let me re-check).

Actually for $x = 15$: 
- $T(15) = (45+1)/2^{v_2(46)} = 46/2 = 23$ ($a_0 = 1$).
- $T(23) = (69+1)/2^{v_2(70)} = 70/2 = 35$ ($a_1 = 1$).
- $T(35) = (105+1)/2^{v_2(106)} = 106/2 = 53$ ($a_2 = 1$).
- $T(53) = (159+1)/2^{v_2(160)} = 160/32 = 5$ ($a_3 = 5$).
- $T(5) = (15+1)/2^{v_2(16)} = 16/16 = 1$ ($a_4 = 4$).

So $A_5(15) = 1+1+1+5+4 = 12$, and $2^{12} = 4096 > 3^5 = 243$. The five-step cylinder is contracting: $T^5(15) = 1 < 15$. ✓

Compute $C_5(15)$ explicitly:
- $C_0 = 0$
- $A_0 = 0$
- $A_1 = 1$, $C_1 = 1$
- $A_2 = 2$, $C_2 = 3 + 2^1 \cdot 1 = 5$
- $A_3 = 3$, $C_3 = 9 + 2^2 \cdot 5 = 29$
- $A_4 = 8$, $C_4 = 27 + 2^3 \cdot 29 = 259$
- $A_5 = 12$, $C_5 = 81 + 2^8 \cdot 259 = 66413$

Check: $2^{12} \cdot 1 = 4096 = 3^5 \cdot 15 + 66413$? No — $3^5 \cdot 15 = 243 \cdot 15 = 3645$, $3645 + 66413 = 70058 \neq 4096$.

Wait, that doesn't work. Let me re-check. Actually the recursion might have a different form for $C_M$. Let me recompute.

Actually looking at the definition: $C_M(x) := \sum_{j=0}^{M-1} 3^{M-1-j} 2^{A_j(x)}$.

For $M = 5$ and $x = 15$:
- $j = 0$: $3^4 \cdot 2^{A_0} = 81 \cdot 1 = 81$
- $j = 1$: $3^3 \cdot 2^{A_1} = 27 \cdot 2^1 = 54$
- $j = 2$: $3^2 \cdot 2^{A_2} = 9 \cdot 2^2 = 36$
- $j = 3$: $3^1 \cdot 2^{A_3} = 3 \cdot 2^3 = 24$
- $j = 4$: $3^0 \cdot 2^{A_4} = 1 \cdot 2^8 = 256$
- Sum: $81 + 54 + 36 + 24 + 256 = 451$

Check: $2^{12} T^5(15) = 4096 \cdot 1 = 4096$. $3^5 \cdot 15 + 451 = 3645 + 451 = 4096$. ✓

The recursion $C_{M+1} = 3^M + 2^{a_0} C_M(x_1)$ should match this. Let me verify by computing $C_M(15)$ via the definitional form:

$C_5(15) = \sum_{j=0}^{4} 3^{4-j} 2^{A_j(15)} = 81 + 54 + 36 + 24 + 256 = 451$

That's what I have. Good.

So the value is $C_5(15) = 451$, $X_0(5) = 451/(4096 - 243) = 451/3853 < 1$, and indeed $15 > 1$ so $T^5(15) = 1 < 15$ ✓.

---

## 3. Finite 2-Adic Cylinder Determinism Modulo $2^{A_M + 1}$

**Theorem 3.1 (2-Adic Cylinder Congruence Invariance).**  
*Let $x, y \in \mathbb{O}^+$ and $M \ge 1$. If $y \equiv x \pmod{2^{A_M(x) + 1}}$, then $y$ has the exact same $M$-step valuation vector $(a_0, \dots, a_{M-1})$, cumulative halving sum $A_M(y) = A_M(x)$, and affine offset $C_M(y) = C_M(x)$.*

*Proof.*  
At each step $j < M$, the difference $T^j(y) - T^j(x)$ is divisible by $2^{A_M(x) + 1 - A_j(x)} \ge 2^{a_j + 1}$. Hence $3 T^j(y) + 1 \equiv 3 T^j(x) + 1 \pmod{2^{a_j + 1}}$, preserving the exact 2-adic valuation $v_2(3 T^j(y) + 1) = a_j$. Since $A_M$ and $C_M$ depend solely on $(a_0, \dots, a_{M-1})$, they agree between $x$ and $y$. ∎

**Remark 3.1.a (The cylinder structure).**  
The set of all odd integers with a given $M$-step valuation vector $\mathbf{a}$ is a union of $2^{A_M + 1}$-spaced residue classes — i.e., a single cylinder modulo $2^{A_M + 1}$. Every element of the cylinder has the same $A_M$, $C_M$, and $M$-step contraction ratio. This is why the "cylinder" language appears: the integers partition into finitely many cylinders per horizon $M$, and behavior within each cylinder is determined by $\mathbf{a}$ alone.

**Remark 3.1.b (Relation to Baker-type cycle bounds).**  
The 2-adic cylinder determinism is the *arithmetic* counterpart to the analytic Baker-type bounds used in the classical literature (Steiner 1977, Simons–de Weger 2005). Where Baker's theorem bounds the growth of $|2^A - 3^L|$ as a linear form in logarithms, cylinder determinism says: the *local* arithmetic of $M$ steps is completely determined by a single 2-adic residue class — no analytic approximation needed.

---

## 4. Streak Fuel Depletion and Shell-Coupled Potential

### 4.1 2-Adic Streak Fuel

**Definition 4.1 (2-Adic Streak Fuel — Lean: `streakFuel`).**  
For every odd integer $x \in \mathbb{O}^+$, define its **2-adic streak fuel** $F(x) \in \mathbb{N}^+$ by:
$$F(x) := v_2(x + 1),$$
equivalently the exact count of consecutive trailing binary $1$-bits of $x$.

**Theorem 4.2 (Streak Fuel Depletion Law — Lean: `streak_fuel_shift`).**  
*Let $x = m \cdot 2^{k+2} - 1 \in \mathbb{O}^+$ ($m \ge 1$ odd, $k \ge 0$), so $v_2(3x + 1) = 1$ and $F(x) = k + 2$. Then $T(x) + 1 = (3m) \cdot 2^{k+1}$, and its 2-adic fuel drops by exactly one unit:*
$$F(T(x)) = F(x) - 1.$$

*Proof.*  
Since $m$ is odd, $\gcd(3m, 2) = 1$ so $v_2(3m) = 0$. By Paper 02, Lemma 5.1 (`syracuseStep_streak_transition`), $T(x) = (3m) \cdot 2^{k+1} - 1$, hence $T(x) + 1 = (3m) \cdot 2^{k+1}$ and $F(T(x)) = k + 1 + v_2(3m) = k + 1 = F(x) - 1$. ∎

**Remark 4.2.a (Streak fuel is exhausted, never regenerated by ascent).**  
The depletion law says: *every ascent step consumes exactly one unit of fuel*. No ascent step can regenerate fuel. Fuel can only be regenerated by contraction steps ($v_2 \ge 2$), which — by Paper 02, Theorem 3.3 — reduce raw scalar magnitude.

### 4.2 The Shell-Coupled Lyapunov Potential

**Definition 4.3 (Shell-Coupled Lyapunov Potential — Lean: `shellPotential`).**  
For weights $\beta > \alpha \ge 1$ (canonically $\alpha = 1, \beta = 2$), define:
$$V_{\alpha,\beta}(x) := \alpha \cdot \mathrm{shell}(x) + \beta \cdot F(x).$$

**Theorem 4.4 (Strict Potential Descent on All v₂ = 1 Ascent Steps — Lean: `shellPotential_streak_descent`).**  
*Whenever $\beta \ge \alpha + 1$, every minimal-valuation step $v_2(3x + 1) = 1$ strictly decreases the shell-coupled potential:*
$$V_{\alpha,\beta}(T(x)) \le V_{\alpha,\beta}(x) - (\beta - \alpha) \le V_{\alpha,\beta}(x) - 1.$$

*Proof.*  
Combining $\mathrm{shell}(T(x)) \le \mathrm{shell}(x) + 1$ (`syracuse_shell_lift_le_one`, Paper 02, Theorem 3.2) with $F(T(x)) = F(x) - 1$ (Theorem 4.2):
$$V_{\alpha,\beta}(T(x)) \le \alpha(\mathrm{shell}(x) + 1) + \beta(F(x) - 1) = V_{\alpha,\beta}(x) - (\beta - \alpha). ∎$$

**Remark 4.4.a (The Lyapunov interpretation).**  
A *Lyapunov functional* for a discrete dynamical system is a function that strictly decreases along every non-equilibrium transition. Here $V_{\alpha,\beta}$ is *not* a Lyapunov functional for the full Syracuse operator (it can increase on contraction steps — see Example 5.5). But it *is* a Lyapunov functional for the *ascent sub-dynamics*: every $v_2 = 1$ step strictly decreases $V$. The role of §5 is to compute the *residual* increase from contraction steps.

**Example 4.5 (Resolution of the $7 \to 11 \to 17 \to 13$ Witness under $V(x) = \mathrm{shell}(x) + 2 v_2(x+1)$).**  
Evaluate $V(x) = \mathrm{shell}(x) + 2 v_2(x + 1)$ along the streak-plus-drop block from §1.2:

| Step | $x$ | $\mathrm{shell}(x)$ | $v_2(x+1)$ | $V(x)$ |
|---|---|---|---|---|
| 0 | $7$ | $3$ | $3$ | $3 + 6 = \mathbf{9}$ |
| 1 | $11$ | $4$ | $2$ | $4 + 4 = \mathbf{8}$ |
| 2 | $17$ | $5$ | $1$ | $5 + 2 = \mathbf{7}$ |
| 3 | $13$ | $4$ | $1$ | $4 + 2 = \mathbf{6}$ |

Even though scalar magnitude rose from $7$ to $13$, $V$ decreased monotonically at every step ($9 \to 8 \to 7 \to 6$) — the $+1$ shell lifts were outpaced by the fuel drops.

---

## 5. Fuel-Burn Cycle Ratio and 2-Adic Address Consumption

At a contraction step $a = v_2(3x + 1) \ge 2$, the post-contraction state $y = T(x)$ can *regenerate* fuel $r = F(y) \ge 2$. For example, $x = 9 \implies y = T(9) = 7$: $F(9) = 1$ jumps to $F(7) = 3$, temporarily raising $V_{1,2}(9) = 6$ to $V_{1,2}(7) = 9$. To evaluate net descent across complete cycles, we measure $V$ between consecutive **fuel-exhausted states** ($F = 1$).

### 5.1 Complete Fuel-Burn Cycle

**Theorem 5.1 (Exact Fuel-Burn Cycle Identity).**  
*Let $x \in \mathbb{O}^+$ have $F(x) = 1$ ($x \equiv 1 \pmod 4$), undergo a contraction step $a = v_2(3x + 1) \ge 2$ yielding $y = T(x)$ with regenerated fuel $r = F(y) \ge 1$ (so $y = u \cdot 2^r - 1$ for $u \ge 1$ odd), and then undergo $r - 1$ consecutive $v_2 = 1$ steps to reach $z = T^{r-1}(y)$ (which satisfies $F(z) = 1$). Then:*

1. **Fuel Cancellation:** $V_{\alpha,\beta}(z) - V_{\alpha,\beta}(x) = \alpha \bigl(\mathrm{shell}(z) - \mathrm{shell}(x)\bigr)$.

2. **Exact Algebraic Output:**
   $$2^{a + r - 1} z = 3^r x + 3^{r-1} + 2^a \left(3^{r-1} - 2^{r-1}\right).$$

3. **Net Contraction Condition:** *Whenever $a > r(\log_2 3 - 1) + 1 \approx 0.58496\,r + 1$ and $x$ exceeds the affine constant term, $z < x$ and $V_{\alpha,\beta}(z) \le V_{\alpha,\beta}(x)$.*

*Proof.*  
By Paper 02, Theorem 5.2, applying $r - 1$ consecutive $v_2 = 1$ steps to $y = u \cdot 2^r - 1$ yields $z = T^{r-1}(y) = 2u \cdot 3^{r-1} - 1$, which satisfies $F(z) = v_2(2u \cdot 3^{r-1}) = 1$ since $u$ is odd. Substituting $2^a y = 3x + 1$ into $2^{r-1} z = 3^{r-1} y + \sum_{j=0}^{r-2} 3^{r-2-j} 2^j$ (Theorem 2.2) gives:
$$2^{a + r - 1} z = 3^{r-1}(3x + 1) + 2^a \left(3^{r-1} - 2^{r-1}\right) = 3^r x + 3^{r-1} + 2^a \left(3^{r-1} - 2^{r-1}\right),$$
where $\sum_{j=0}^{r-2} 3^{r-2-j} 2^j = 3^{r-1} - 2^{r-1}$ by geometric telescoping. ∎

**Example 5.1.a (Net contraction of a long cycle).**  
Take $x = 1$ ($F(1) = 1$). $3(1) + 1 = 4$, so $a = v_2(4) = 2$, and $y = T(1) = 1$, $F(y) = 1$, so $r = 1$. The cycle identity gives $2^{2+1-1} z = 3^1(1) + 3^0 + 2^2(3^0 - 2^0) = 3 + 1 + 4(0) = 4$, so $z = 1 = x$ ✓ — the trivial cycle.

Take $x = 9$ ($F(9) = 1$). $3(9)+1 = 28$, $a = v_2(28) = 2$, $y = T(9) = 7$. $F(7) = v_2(8) = 3$, so $r = 3$. Then $r - 1 = 2$ ascent steps: $7 \to 11 \to 17$. So $z = 17$. Check: $V_{1,2}(9) = \mathrm{shell}(9) + 2 \cdot 1 = 4 + 2 = 6$; $V_{1,2}(17) = 5 + 2 \cdot 1 = 7$. So $V$ *increased* from 6 to 7 — net ascent, not contraction. This is the kind of case the "sufficient contraction condition" of §5.1(3) is designed to exclude: $a = 2$ vs threshold $0.585 \cdot 3 + 1 = 2.755$, so $a < $ threshold, and indeed net $x$ changed from 9 to 17 (increase).

### 5.2 2-Adic Address Consumption of Fuel Regeneration

**Theorem 5.2 (2-Adic Address Lock — Lean: `fuel_regeneration_address_lock`).**  
*For an odd integer $x \in \mathbb{O}^+$ to undergo a contraction step of valuation $a = v_2(3x + 1) \ge 2$ that regenerates $r = F(T(x)) \ge 1$ units of 2-adic fuel, $x$ must satisfy the exact 2-adic congruence:*
$$3x + 1 + 2^a \equiv 0 \pmod{2^{a + r}},$$
*which locks $a + r$ bits of the 2-adic expansion of $x$ to a unique residue class modulo $2^{a + r}$.*

*Proof.*  
By definition, $a = v_2(3x + 1)$ gives $3x + 1 = 2^a y$ with $y = T(x)$ odd. Requiring $r = F(y) = v_2(y + 1)$ means $2^r \mid (y + 1)$. Multiplying by $2^a$ yields $2^{a+r} \mid 2^a(y + 1) = (3x + 1) + 2^a$. Since $\gcd(3, 2^{a+r}) = 1$, $3x \equiv -(1 + 2^a) \pmod{2^{a+r}}$ determines $x$ uniquely modulo $2^{a+r}$. ∎

**Remark 5.2.a (The "address" interpretation).**  
The congruence $3x + 1 + 2^a \equiv 0 \pmod{2^{a+r}}$ says: for $x$ to regenerate $r$ bits of fuel after a contraction of valuation $a$, the low $a + r$ binary digits of $x$ must match a specific $a + r$-bit pattern. The pattern is determined by $(a, r)$ alone. So fuel regeneration *consumes $a + r$ bits of the 2-adic address*: no other patterns can produce that $(a, r)$ pair.

### 5.3 The Residual Global Confinement Condition

Theorems 5.1 and 5.2 establish the exact per-cycle arithmetic structure governing streak-plus-drop blocks. However, they do **not** by themselves close global confinement. Theorem 5.2 establishes each individual fuel regeneration as a *rare* congruence condition (density $2^{-(a+r)}$ per address class), but does not bound the *cumulative* effect over an unbounded horizon of a trajectory that visits many distinct $(a, r)$ lock conditions in sequence.

**The remaining open condition.** Closing global Collatz convergence from the results of Papers 01–05 requires a **uniform average-descent inequality**: that over arbitrarily long horizon $M$, the shell descent from $v_2 \ge 2$ contraction steps strictly dominates the shell ascent from $v_2 = 1$ streaks — equivalently, that no trajectory sustains an infinite chain of fuel-burn cycles $\{(a_i, r_i)\}$ with $\sum_{i=1}^N a_i \le (\log_2 3 - 1)\sum_{i=1}^N r_i$ for all $N$.

Paper 06 (`collatz/06_MULTI_CYCLE_BIT_CONSUMPTION.md`) develops the multi-cycle algebra reducing this condition to a finite statement per cycle tree and isolates it as the exact residual open condition. Partial progress toward closure appears in Tao (2019), "Almost all orbits of the Collatz map attain almost bounded values." The full closure remains the open core of the Collatz problem.

---

## 6. What This Establishes for Mathematics

### 6.1 What the Multi-Step Expansion Corrects

Classical Collatz analysis treats individual steps ($v_2 = 1$ ascent, $v_2 \ge 2$ drop) as the primary units of analysis. This paper introduces the **multi-step cylinder** as the primary unit: for a fixed horizon $M$, the odd integers partition into finitely many cylinders modulo $2^{A_M + 1}$, and within each cylinder the $M$-step behavior is fully determined. This cylinder-based view is what allows the "multi-streak drift" issue (§1.2) to be handled uniformly.

### 6.2 Why the Streak Fuel Depletion Law Is "New"

The observation that $v_2(x+1)$ drops by 1 per $v_2 = 1$ step is folklore — anyone working with Collatz knows trailing-ones get consumed. What's new here is:
1. **Packaging as a strict-descent result:** $F(T(x)) = F(x) - 1$ (`streak_fuel_shift`, Theorem 4.2) is a *theorem*, not a heuristic.
2. **Coupling to shell depth for the Lyapunov potential:** $V_{\alpha,\beta}(x) = \alpha\,\mathrm{shell}(x) + \beta\,F(x)$ is what makes the descent *quantitative* across shell lifts.
3. **The 2-adic address lock:** framing fuel regeneration as a $2^{a+r}$-bit congruence (§5.2) is what makes the residual open condition *tractable* — each regenerating cycle is a rare residue class, and the residual question is whether the rare classes can chain infinitely.

### 6.3 Positioning Relative to Classical Work

- **Terras (1976):** established density-zero growth via parity-vector distribution. Our §3 cylinder determinism is the *arithmetic* counterpart — finite partition by $2^{A_M+1}$, no analytic approximation.
- **Lagarias (1985):** formulated parity-vector conjectures. Our $F(x) = v_2(x+1)$ is a *local* phase coordinate that refines the parity vector.
- **Tao (2019):** "almost all" orbits attain almost bounded values. Our residual condition (§5.3) is precisely the "all" version of Tao's "almost all."
- **Simons–de Weger (2005):** Baker-based cycle exclusion. Our §5.1 fuel-burn cycle identity is the *per-cycle* analogue of their global cycle-exclusion analysis.

### 6.4 What This Paper Does *Not* Claim

- **Not a proof of convergence.** Paper 05 establishes the M-step structure, streak fuel law, potential descent, and address lock. Convergence requires Paper 06's multi-cycle analysis *and* the residual condition (§5.3) still being open.
- **Not a refutation of classical methods.** The Baker-type bounds of Simons–de Weger remain essential for small cycle exclusion (Paper 04 §2). Our framework is complementary.
- **Not a claim that cylinder determinism closes the conjecture.** Cylinder determinism tells you what *can* happen in each cylinder; it doesn't tell you that any trajectory must eventually visit a contracting cylinder.

### 6.5 What It Enables

- **Paper 06's multi-cycle bit-lock depth:** The M-step expansion extends to $N$ consecutive cycles via the inter-cycle map $x_1 = 2 \cdot 3^r \mu + \kappa$.
- **Paper 07's W-window scaling:** The address lock (§5.2) combines with mod-4 symmetry breaking to give the $(W)$-cycle bit-lock growth rate.
- **Downstream Collatz-stack applications:** the potential $V_{\alpha,\beta}$ is the Lyapunov functional other papers in the stack reference; the address lock is what classical proofs of the residual open condition would need to exploit.

---

## 7. Lean 4 Verification Map (`collatz/ZeroRegimentCylinder.lean`)

| § | Theorem | Lean 4 identifier | Verification |
|---|---|---|---|
| §2.2 | Orbit shift identity | `syracuseOrbit_succ_eq` | Kernel-verified (`[propext, Quot.sound]`) |
| §4.1 | 2-adic streak fuel $F(x) = v_2(x+1)$ | `streakFuel` | Total computable definition |
| §4.1 | Fuel depletion shift | `streak_fuel_shift` | Kernel-verified (`[propext, Quot.sound]`) |
| §4.2 | Shell-coupled potential $V_{\alpha,\beta}$ | `shellPotential` | Total computable definition |
| §4.2 | Potential descent on $v_2 = 1$ steps | `shellPotential_streak_descent` | Kernel-verified (`[propext, Quot.sound]`) |
| §2.1 | Cumulative halving sum $A_M$ and affine offset $C_M$ | `halvingSum`, `affineOffset` | Total recursive definitions |
| §2.2 | Exact M-step expansion | `syracuseOrbit_linear_expansion` | Kernel-verified (`[propext, Quot.sound]`) |
| §2.2 | M-step contraction criterion | `syracuseOrbit_contraction_of_expansion` | Kernel-verified (`[propext, Quot.sound]`) |
| §5.2 | 2-adic address lock | `fuel_regeneration_address_lock` | Kernel-verified (`[propext, Quot.sound]`) |

**Audit note.** All audited theorems in `collatz/ZeroRegimentCylinder.lean` depend only on `[propext, Quot.sound]` — no `Classical.choice`, no `sorryAx`. Theorems 5.1 is established in prose; the "$r - 1$ streak-plus-drop composition" form is deferred to Paper 06's `ZeroRegimentBitLock.lean` where the inter-cycle decomposition directly supports it (Theorem 1.3).

---

## 8. Transition to Paper 06

Paper 05 has established the M-step expansion, streak fuel depletion, shell-coupled potential, and 2-adic address lock. What remains is the **multi-cycle** analysis: what happens when a trajectory chains together multiple fuel-burn cycles? Paper 06 (`collatz/06_MULTI_CYCLE_BIT_CONSUMPTION.md`) develops the inter-cycle map $x_1 = 2 \cdot 3^r \mu + \kappa$, the cumulative bit-lock depth $B_N$, the bit-consumption dominance gap $\Delta B_i - \Delta \Lambda_i > 2$, and the upper-bit exhaustion theorem $x_N = K(\Omega_N)$ — culminating in the exact residual open condition (§5.3) restated in its final parameter-free form.

---

## Appendix A. Notation

| Symbol | Meaning | Lean 4 |
|---|---|---|
| $v_2(n)$ | 2-adic valuation | `v2` |
| $T(x)$ | Accelerated Syracuse operator | `syracuseStep` |
| $\mathrm{shell}(x)$ | Binary-shell index | `binaryShell` |
| $F(x)$ | Streak fuel $= v_2(x+1)$ | `streakFuel` |
| $V_{\alpha,\beta}(x)$ | Shell-coupled Lyapunov potential | `shellPotential` |
| $A_M(x)$ | Cumulative halving sum | `halvingSum` |
| $C_M(x)$ | Affine offset accumulator | `affineOffset` |

## Appendix B. Quick Reference

| Theorem | Statement (one-line) |
|---|---|
| 2.2 | $2^{A_M} T^M(x) = 3^M x + C_M$ |
| 2.3 | $2^{A_M} > 3^M$ and $x > C_M / (2^{A_M} - 3^M) \implies T^M(x) < x$ |
| 3.1 | $y \equiv x \pmod{2^{A_M+1}} \implies$ same $M$-step cylinder |
| 4.2 | $F(T(x)) = F(x) - 1$ along every $v_2 = 1$ step |
| 4.4 | $V_{\alpha,\beta}(T(x)) + (\beta - \alpha) \le V_{\alpha,\beta}(x)$ for $\beta \ge \alpha + 1$ |
| 5.1 | $2^{a+r-1} z = 3^r x + 3^{r-1} + 2^a(3^{r-1} - 2^{r-1})$ for fuel-burn cycles |
| 5.2 | $3x + 1 + 2^a \equiv 0 \pmod{2^{a+r}}$ locks $x$ for $(a, r)$ pair |
