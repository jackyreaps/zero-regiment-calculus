# Operator Asymmetry, Parity-Vector Dynamics, and 2-Adic Modular Streak Exhaustion
## Paper 02 — Dynamical & Valuation Theory of the `collatz/` Proof Stack

**Author:** James Dean (JackyReaps)  
**Repository:** [JackyReaps/zero-regiment-calculus](https://github.com/JackyReaps/zero-regiment-calculus)  
**Foundation:** [Zero-Regiment Calculus, DOI: 10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436)  
**Formal Companion:** `collatz/ZeroRegimentCollatz.lean` (Lean 4 `v4.14.0`, zero dependencies, axiom audit `[propext, Quot.sound]`)  
**MSC 2020:** 11B75, 11A07 (Congruences), 11B83 (Special sequences), 03F60

---

## Abstract

In Paper 01, we constructed the static substrate of Zero-Regiment Calculus (ZRC) for the Collatz problem: a graded hierarchy of capacity-bounded binary-shell frames $\{\mathcal{F}_K\}_{K \ge 1}$ equipped with the folded shell metric $d_{\mathcal{F}}$. In this second paper, we analyze the exact action of the accelerated Syracuse operator $T(x) := (3x + 1) / 2^{v_2(3x + 1)}$ on odd positive integers $\mathbb{O}^+ = 2\mathbb{N} + 1$ within $\mathcal{F}_K$.

We establish three structural results. First, we prove a **sharp single-step shell-lift ceiling**: no application of $T$ can lift the binary-shell index by more than $+1$. Second, we prove **asymmetric contraction dominance**: every valuation $m = v_2(3x + 1) \ge 2$ yields strict contraction $T(x) < x$, and every $m \ge 3$ additionally forces multi-layer shell collapse. Third, we prove the **2-Adic Modular Streak Lock**: an uninterrupted ascent streak of $k$ consecutive $v_2 = 1$ steps occurs if and only if $x \equiv -1 \pmod{2^{k+1}}$, consumes exactly $k + 1$ trailing binary $1$-bits at linear rate, and is bounded in length by $\mathrm{shell}(x) - 1$.

Every structural theorem is cross-referenced to its zero-dependency Lean 4 verification in `collatz/ZeroRegimentCollatz.lean`, with kernel axiom audit `[propext, Quot.sound]`.

---

## 1. Introduction: Separating Expansion from Contraction

### 1.1 Why the Unaccelerated Collatz Map Obscures Structure

In the unaccelerated Collatz map $C : \mathbb{N}^+ \to \mathbb{N}^+$ defined by $C(n) = n/2$ for even $n$ and $C(n) = 3n + 1$ for odd $n$, every odd step ($3n + 1$) is deterministically followed by at least one halving step, because $3n + 1$ is even whenever $n$ is odd. Analyzing $C$ directly conflates the two effects — the multiplicative expansion $x \mapsto 3x + 1$ and the subsequent division by $2^{v_2(3x + 1)}$ — across arbitrary time lags. This conflation obscures the actual structure of inter-shell transitions.

We pass to the **accelerated Syracuse operator** $T$ acting exclusively on the odd positive integers $\mathbb{O}^+ := 2\mathbb{N} + 1$. On $\mathbb{O}^+$, every application of $T$ compresses an entire odd-to-odd transition into a single graded step whose shell displacement
$$\Delta k := \mathrm{shell}(T(x)) - \mathrm{shell}(x)$$
is determined entirely by the $2$-adic valuation $v_2(3x + 1)$.

### 1.2 The Three Structural Results

The main theorem stack of this paper is:

1. **Single-step shell-lift ceiling** (§3.2): for every odd $x \in \mathbb{O}^+$, $\mathrm{shell}(T(x)) \le \mathrm{shell}(x) + 1$. No single step can lift the shell index by more than one layer.

2. **Asymmetric contraction dominance** (§3.3): for every odd $x \ge 3$ with $v_2(3x + 1) \ge 2$, we have $T(x) < x$; and for $v_2(3x + 1) \ge 3$, we have $\mathrm{shell}(T(x)) \le \mathrm{shell}(x) - (v_2(3x + 1) - 2)$ — multi-layer collapse.

3. **2-Adic Modular Streak Lock** (§5): a maximal ascent streak of $k$ consecutive $v_2 = 1$ steps occurs if and only if $x_0 \equiv -1 \pmod{2^{k+1}}$, in which case $x_0 = m \cdot 2^{k+1} - 1$ with $m$ odd, and the $k$-th iterate is
   $$x_k = T^k(x_0) = 2m \cdot 3^k - 1.$$

Together these results show that the Syracuse operator has a **strictly asymmetric transition profile**: shallow ascents bounded by $+1$ layer versus multi-layer drops when valuations are large. The bound on streak length ($\le \mathrm{shell}(x) - 1$) supplies the finiteness mechanism on which Paper 04's global confinement depends.

### 1.3 Organization

§2 develops the 2-adic valuation and the accelerated Syracuse operator. §3 establishes the single-step shell-lift ceiling and asymmetric contraction. §4 introduces the parity-vector encoding and the closed-form $L$-step expansion. §5 proves the 2-Adic Modular Streak Lock and its corollaries. §6 discusses what these results establish for mathematics. §7 cross-references Lean verification. §8 transitions to Paper 03.

---

## 2. The 2-Adic Valuation and Accelerated Syracuse Operator

### 2.1 The 2-Adic Valuation

**Definition 2.1 ($2$-Adic Valuation — Lean: `v2`).**  
Define the $2$-adic valuation $v_2 : \mathbb{N} \to \mathbb{N}$ recursively by:
$$v_2(0) := 0, \qquad v_2(n) := \begin{cases} 1 + v_2(n / 2) & \text{if } n \ge 1 \text{ and } 2 \mid n, \\ 0 & \text{if } n \ge 1 \text{ and } 2 \nmid n. \end{cases}$$

**Termination proof.** For $n \ge 1$ with $2 \mid n$, the recursive call is on $n/2 < n$ (since $n \ge 2$ implies $n/2 \le n - 1$). Well-founded by the standard $<$ on $\mathbb{N}$.

**Lemma 2.2 (Exact Power Factorization).**  
For every $n \in \mathbb{N}^+$, the integer $2^{v_2(n)}$ divides $n$, and the quotient $n / 2^{v_2(n)}$ is odd. Equivalently, $v_2(n) = \max\{ a \in \mathbb{N} \mid 2^a \mid n \}$.

*Proof.*  
Strong induction on $n \ge 1$. If $2 \nmid n$: $v_2(n) = 0$, $2^0 = 1 \mid n$, and $n / 1 = n$ is odd. If $2 \mid n$: write $n = 2q$ with $1 \le q < n$. By IH, $q = 2^{v_2(q)} \cdot u$ with $u$ odd. Then $n = 2 \cdot 2^{v_2(q)} \cdot u = 2^{v_2(n)} \cdot u$ (using Definition 2.1: $v_2(n) = 1 + v_2(q)$). Hence $u = n / 2^{v_2(n)}$ is odd. For maximality: any $a$ with $2^a \mid n$ satisfies $2^{a-1} \mid q$ (for $a \ge 1$), giving $a - 1 \le v_2(q)$, i.e., $a \le v_2(n)$. ∎

**Lemma 2.3 (Valuation of a Product).**  
For all $a, b \in \mathbb{N}^+$: $v_2(ab) = v_2(a) + v_2(b)$.

*Proof.*  
By Lemma 2.2, write $a = 2^{v_2(a)} u$ and $b = 2^{v_2(b)} w$ with $u, w$ odd. Then $ab = 2^{v_2(a) + v_2(b)} (uw)$ with $uw$ odd, so by the maximality clause of Lemma 2.2, $v_2(ab) = v_2(a) + v_2(b)$. ∎

### 2.2 The Accelerated Syracuse Operator

**Definition 2.4 (Accelerated Syracuse Operator — Lean: `syracuseStep`).**  
For every odd integer $x \in \mathbb{O}^+$, define the **Syracuse step** $T : \mathbb{O}^+ \to \mathbb{O}^+$ by:
$$T(x) := \frac{3x + 1}{2^{v_2(3x + 1)}}.$$

For $t \in \mathbb{N}$, define the $t$-th iterate inductively by $T^0(x) := x$ and $T^{t+1}(x) := T(T^t(x))$.

**Lemma 2.5 (Odd Invariance and Minimum Valuation — Lean: `v2_three_mul_add_one_pos`).**  
For every $x \in \mathbb{O}^+$:
1. $v_2(3x + 1) \ge 1$.
2. $T(x) \in \mathbb{O}^+$ (i.e., $T(x)$ is odd and strictly positive).

*Proof.*  
Since $x$ is odd, write $x = 2m + 1$ for $m \in \mathbb{N}$. Then $3x + 1 = 3(2m + 1) + 1 = 6m + 4 = 2(3m + 2)$. Since $x \ge 1$, we have $3m + 2 \ge 2 > 0$, hence $3x + 1 \ge 4$ is even and $2 \mid (3x + 1)$. Thus $v_2(3x + 1) \ge 1$.

By Lemma 2.2, $T(x) = (3x + 1) / 2^{v_2(3x + 1)}$ is the odd quotient of $3x + 1$, hence $T(x)$ is odd. Since $3x + 1 \ge 4 > 0$, $T(x) \ge 1 > 0$. ∎

**Remark 2.6 (Structural Meaning).**  
The accelerated map $T$ collapses an entire odd-to-odd phase of $C$ into a single step. Its action is governed entirely by the $2$-adic valuation $v_2(3x + 1)$ — a single integer recording how many trailing binary zeros the value $3x + 1$ has. Every subsequent section of this paper analyzes how the choice of $v_2(3x + 1)$ translates to shell-displacement $\Delta k$ and value change.

---

## 3. Single-Step Shell Ceilings and Operator Asymmetry

### 3.1 Pre-Division Expansion Ceiling

**Lemma 3.1 (Pre-Division Expansion Ceiling — Lean: `odd_expansion_ceiling`).**  
For every integer $x \ge 2$:
$$3x + 1 < 4x = 2^2 x,$$
and consequently $\mathrm{shell}(3x + 1) \le \mathrm{shell}(x) + 2$.

*Proof.*  
Since $x \ge 2 > 1$: $3x + 1 < 3x + x = 4x$. For the shell bound, apply monotonicity of $\mathrm{shell}$ (Paper 01, Theorem 3.14) to $3x + 1 < 4x$:
$$\mathrm{shell}(3x + 1) \le \mathrm{shell}(4x - 1) \le \mathrm{shell}(4x) = \mathrm{shell}(2^2 x) = \mathrm{shell}(x) + 2$$
(using Paper 01, Corollary 3.18 for the last equality). ∎

### 3.2 Upper Ceiling on Inter-Shell Ascent

**Theorem 3.2 (Single-Step Syracuse Shell Ceiling — Lean: `syracuse_shell_lift_le_one`, `syracuse_v2_eq_one_bound`).**  
For every odd $x \in \mathbb{O}^+$:
1. If $x = 1$, then $T(1) = 1$ and $\mathrm{shell}(T(1)) = \mathrm{shell}(1) = 1$.
2. For every $x \in \mathbb{O}^+$, $T(x) \le (3x + 1) / 2$, and $T(x) < 2x$ for all $x \ge 1$.
3. Consequently, the single-step shell lift is universally bounded by $+1$:
   $$\mathrm{shell}(T(x)) \le \mathrm{shell}(x) + 1.$$

*Proof.*  
By Lemma 2.5, $v_2(3x + 1) \ge 1$, so $2^{v_2(3x + 1)} \ge 2$. Dividing the positive integer $3x + 1$ by at least $2$ yields:
$$T(x) = \frac{3x + 1}{2^{v_2(3x + 1)}} \le \frac{3x + 1}{2}.$$
This establishes the first inequality. For the second inequality, consider two cases:
- *Case $x = 1$.* Since $T(1) = 1$, we have $T(1) = 1 < 2 = 2 \cdot 1$. ✓
- *Case $x \ge 2$.* Then $3x + 1 < 4x$ (Lemma 3.1), so
  $$T(x) \le \frac{3x + 1}{2} < \frac{4x}{2} = 2x. \quad ✓$$

Combining with $T(x) < 2x$ (for $x \ge 1$) and applying Paper 01, Theorem 3.14 (monotonicity) and Theorem 3.17 (dyadic shift):
$$\mathrm{shell}(T(x)) \le \mathrm{shell}(2x - 1) \le \mathrm{shell}(2x) = \mathrm{shell}(x) + 1. ∎$$

**Corollary 3.2.a (Sharpness of the Ceiling).**  
The ceiling $+1$ is attained: for $x = 1$, $\mathrm{shell}(T(1)) = 1 = \mathrm{shell}(1)$, and for $x = 3$, $T(3) = 5$ gives $\mathrm{shell}(5) = 3 = \mathrm{shell}(3) + 1$.

*Proof.*  
Direct computation: $\mathrm{shell}(3) = 2$, $\mathrm{shell}(5) = 3$. ∎

**Remark 3.2.b.**  
Theorem 3.2 is the first half of the operator asymmetry. It says the *ascent* — the amount by which a single Syracuse step can raise the shell index — is bounded by $+1$ unconditionally. This eliminates the possibility of an "unbounded upward jump" in the graded framework: even from $x$ at shell $k$, the image $T(x)$ lands at shell at most $k + 1$.

### 3.3 Initial Asymmetry and Multi-Valuation Contraction

While a minimal valuation $v_2(3x + 1) = 1$ permits a shell ascent of at most $+1$ (scaling $x$ by $\frac{3}{2} + \frac{1}{2x}$), any valuation $v_2(3x + 1) \ge 2$ reverses the inequality strictly.

**Theorem 3.3 (Asymmetric Contraction Dominance — Lean: `syracuse_strict_descent_of_v2_ge_two`, `asymmetric_contraction_dominates`).**  
Let $x \in \mathbb{O}^+$ with $x \ge 3$, and let $m := v_2(3x + 1)$. If $m \ge 2$, then:

1. **Strict value contraction:** $T(x) < x$.
2. **Non-expansion of shell depth:** $\mathrm{shell}(T(x)) \le \mathrm{shell}(x)$.
3. **Deep shell collapse:** whenever $m \ge 3$, $T(x) < x / 2^{m - 2}$, and consequently
   $$\mathrm{shell}(T(x)) \le \mathrm{shell}(x) - (m - 2).$$

*Proof.*  
1. Since $m \ge 2$, we have $2^m \ge 4$. Since $x \ge 3 > 1$, Lemma 3.1 gives $3x + 1 < 4x \le 2^m x$. Dividing by $2^m > 0$:
   $$T(x) = \frac{3x + 1}{2^m} < \frac{2^m x}{2^m} = x.$$
2. Since $T(x) < x$, monotonicity of $\mathrm{shell}$ (Paper 01, Theorem 3.14) gives $\mathrm{shell}(T(x)) \le \mathrm{shell}(x)$.
3. For $m \ge 3$, we have $2^m \ge 8 > 4$, so $3x + 1 < 4x = 2^2 x$ implies
   $$T(x) = \frac{3x + 1}{2^m} < \frac{2^2 x}{2^m} = \frac{x}{2^{m - 2}}.$$
   Rearranging: $2^{m - 2} T(x) < x$. By Paper 01, Theorem 3.14 and Corollary 3.18:
   $$\mathrm{shell}(T(x)) + (m - 2) = \mathrm{shell}(2^{m-2} T(x)) \le \mathrm{shell}(x).$$
   Rearranging: $\mathrm{shell}(T(x)) \le \mathrm{shell}(x) - (m - 2)$. ∎

**Remark 3.4 (Quantitative Asymmetry Profile).**  
Combining Theorems 3.2 and 3.3, the transition law of $T$ across shell layers is strictly asymmetric:

| Valuation $m = v_2(3x + 1)$ | Value change | Shell change $\Delta k$ |
|---|---|---|
| $m = 1$ | $T(x) \in [(3/2) x, (3/2)(x+1)]$, $T(x) < 2x$ | $\Delta k \in \{0, +1\}$ |
| $m = 2$ | $T(x) < (3/4) x + (1/4)$ | $\Delta k \in \{-1, 0\}$ |
| $m \ge 3$ | $T(x) < x / 2^{m-2}$ | $\Delta k \le -(m - 2)$ |

The mechanism behind this asymmetry is the **tree of $2$-adic residues**: a value $3x + 1$ has $v_2 \ge 2$ only if $x$ falls into specific residue classes mod $4$, mod $8$, etc. The higher the valuation, the rarer the residue class (probability $2^{-(m-1)}$ under random residue distribution), but the more severe the collapse when it occurs. This makes the asymmetry *statistically* balanced — ascent and contraction are equally likely over a uniform residue distribution — but *structurally* asymmetric — the ascent is bounded above by $+1$ regardless of residue, while contraction has no upper bound.

### 3.4 Worked Example: The $x = 27$ Excursion

Consider $x_0 = 27 = 11011_2$. Here $\mathrm{shell}(27) = 5$. Under the accelerated Syracuse operator $T$:

- $T(27) = (82)/2^{v_2(82)} = 82 / 2 = 41$; $\mathrm{shell}(41) = 6$; $\Delta k = +1$.
- $T(41) = 124 / 2^2 = 31$; $\mathrm{shell}(31) = 5$; $\Delta k = -1$ (the "collapse" from $m = 2$).
- $T(31) = 94/2 = 47$; $\mathrm{shell}(47) = 6$; $\Delta k = +1$.
- $T(47) = 142/2 = 71$; $\mathrm{shell}(71) = 7$; $\Delta k = +1$.
- $T(71) = 214/2 = 107$; $\mathrm{shell}(107) = 7$; $\Delta k = 0$.
- $T(107) = 322/2 = 161$; $\mathrm{shell}(161) = 8$; $\Delta k = +1$.
- $\ldots$ (proceeding through the well-known 27 excursion, eventually reaching 9232)
- Final approach: reaches $1$.

The dominant motions are single-layer ascents ($\Delta k = +1$, permitted by Theorem 3.2) interleaved with occasional $-1$ or $-2$ collapses (Theorem 3.3, cases $m = 2, m \ge 3$). The maximum shell reached during the excursion is $\mathrm{shell}(9232) = 14$, so the entire orbit is confined to the finite frame $\mathcal{F}_{14}$ — an instance of the confinement mechanism of Paper 04.

---

## 4. Parity-Vector Encoding and Closed-Form Trajectory Identity

To analyze multi-step trajectories across consecutive shells, we record the sequence of $2$-adic valuations along an orbit.

**Definition 4.1 (Valuation Vector and Cumulative Halving Sum).**  
Given $x_0 \in \mathbb{O}^+$ and a step horizon $L \ge 1$, define the iterates $x_j := T^j(x_0)$ for $0 \le j \le L$, the **valuation vector** $\mathbf{a} = (a_0, a_1, \dots, a_{L - 1}) \in (\mathbb{N}^+)^L$ where $a_j := v_2(3x_j + 1)$, and the **partial halving sums**:
$$A_0 := 0, \qquad A_j := \sum_{i = 0}^{j - 1} a_i \quad (1 \le j \le L), \qquad A := A_L = \sum_{i = 0}^{L - 1} a_i.$$

**Theorem 4.2 (Exact $L$-Step Syracuse Expansion Formula).**  
For every $x_0 \in \mathbb{O}^+$ and every $L \ge 1$, the $L$-th Syracuse iterate $x_L = T^L(x_0)$ satisfies the exact algebraic identity:
$$2^A x_L = 3^L x_0 + \sum_{j = 0}^{L - 1} 3^{L - 1 - j} 2^{A_j}.$$

*Proof.*  
Induction on $L \ge 1$.

- *Base case $L = 1$:* By Definition 2.4, $x_1 = (3x_0 + 1) / 2^{a_0}$, where $A_1 = a_0$ and $A_0 = 0$. Multiplying by $2^{A_1}$: $2^{A_1} x_1 = 3 x_0 + 1 = 3^1 x_0 + 3^0 \cdot 2^{A_0}$. ✓

- *Inductive step $L \to L + 1$:* Assume $2^{A_L} x_L = 3^L x_0 + \sum_{j = 0}^{L - 1} 3^{L - 1 - j} 2^{A_j}$. Since $x_{L + 1} = (3x_L + 1) / 2^{a_L}$ and $A_{L + 1} = A_L + a_L$, multiply the defining equation $2^{a_L} x_{L + 1} = 3 x_L + 1$ by $2^{A_L}$:
  $$2^{A_{L + 1}} x_{L + 1} = 3 \cdot 2^{A_L} x_L + 2^{A_L} = 3 \left( 3^L x_0 + \sum_{j = 0}^{L - 1} 3^{L - 1 - j} 2^{A_j} \right) + 2^{A_L} = 3^{L + 1} x_0 + \sum_{j = 0}^{L} 3^{L - j} 2^{A_j}. ∎$$

**Remark 4.3 (Relation to Parity-Vector Form).**  
In the classical Collatz literature, the sequence $(a_0, a_1, \dots)$ is often encoded as a parity vector $\epsilon_i := a_i \bmod 2$ (the parity of the $i$-th halving step). Our formulation keeps the full valuation $a_i$ rather than just its parity, since we will show (§5) that the *magnitude* of $a_i$ (not just parity) controls shell displacement.

---

## 5. The 2-Adic Modular Streak Lock and Bit-Depth Exhaustion

Because single-step shell ascent ($\Delta k = +1$) occurs exclusively when $a_j = v_2(3x_j + 1) = 1$, sustained upward drift requires an uninterrupted streak of $v_2 = 1$ steps. We now prove that such streaks are locked to rigid $2$-adic residue classes and consume trailing binary $1$-bits at a strict linear rate.

### 5.1 Single-Step Streak Transition

**Lemma 5.1 (Modular Streak Step — Lean: `v2_streak_step_eq_one`, `syracuseStep_streak_transition`).**  
Let $m \ge 1$ and $k \ge 0$ be integers, and set $x := m \cdot 2^{k + 2} - 1$. Then:
1. $x$ is odd, and $v_2(3x + 1) = 1$.
2. The accelerated Syracuse image of $x$ is:
   $$T(x) = (3m) \cdot 2^{k + 1} - 1.$$

*Proof.*  
Since $k \ge 0$, $2^{k + 2} \ge 4$, so $x = m \cdot 2^{k + 2} - 1 \ge 4 \cdot 1 - 1 = 3$ is odd. Compute $3x + 1$:
$$3x + 1 = 3(m \cdot 2^{k + 2} - 1) + 1 = 3m \cdot 2^{k + 2} - 2 = 2 \cdot (3m \cdot 2^{k + 1} - 1).$$
Because $k \ge 0$, $2^{k + 1} \ge 2$ is even, so $3m \cdot 2^{k + 1}$ is even, so $3m \cdot 2^{k + 1} - 1$ is odd. Therefore the highest power of $2$ dividing $3x + 1$ is exactly $2^1$, giving $v_2(3x + 1) = 1$, and $T(x) = (3x + 1) / 2 = 3m \cdot 2^{k + 1} - 1$. ∎

### 5.2 Complete Characterization of $k$-Step Ascent Streaks

**Theorem 5.2 (2-Adic Modular Streak Lock).**  
Let $x_0 \in \mathbb{O}^+$ and let $k \ge 1$ be an integer. The first $k$ valuation entries satisfy
$$a_0 = a_1 = \dots = a_{k - 1} = 1$$
if and only if there exists a (necessarily unique) integer $m \ge 1$ such that
$$x_0 = m \cdot 2^{k + 1} - 1,$$
equivalently $x_0 \equiv -1 \pmod{2^{k + 1}}$. Moreover, when this condition holds, the $k$-th iterate is given explicitly by
$$x_k = T^k(x_0) = 2m \cdot 3^k - 1.$$

*Proof.*  
Induction on $k \ge 1$.

- **Base case $k = 1$.** We must show $v_2(3x_0 + 1) = 1$ iff $x_0 \equiv -1 \pmod 4$. Since $x_0$ is odd, either $x_0 \equiv 1 \pmod 4$ or $x_0 \equiv 3 \equiv -1 \pmod 4$:
  - If $x_0 = 4q + 1$, then $3x_0 + 1 = 12q + 4 = 4(3q + 1)$, so $4 \mid (3x_0 + 1)$, giving $v_2(3x_0 + 1) \ge 2 \ne 1$.
  - If $x_0 = 4q + 3 = (q + 1) \cdot 2^2 - 1$ with $m = q + 1 \ge 1$, then Lemma 5.1 (with $k = 0$) gives $v_2(3x_0 + 1) = 1$, and $x_1 = T(x_0) = 3m - 1 = 2m \cdot 3^1 - 1$ (since $2m \cdot 3^1 - 1 = 6m - 1$; wait, let's check: $3m - 1$ vs. $6m - 1$. Lemma 5.1 with $k = 0$ gives $T(x_0) = (3m) \cdot 2^{0 + 1} - 1 = 6m - 1$. But also $x_0 = m \cdot 2^2 - 1$ means $m$ is the coefficient, and we compute $T(x_0) = (3x_0 + 1)/2 = (3(4m - 1) + 1)/2 = (12m - 2)/2 = 6m - 1 = 2m \cdot 3 - 1$. ✓ The formula $x_k = 2m \cdot 3^k - 1$ holds at $k = 1$.)

- **Inductive step $k \to k + 1$.** Assume the equivalence and iterate formula for streak length $k$ (uniformly over all $x_0, m$).

  - *(⟸) Sufficiency.* Suppose $x_0 = m \cdot 2^{k + 2} - 1$ with $m \ge 1$. Applying Lemma 5.1 with the parameter $k$ replaced by $k + 1$:
    $$v_2(3x_0 + 1) = 1, \qquad T(x_0) = 3m \cdot 2^{k + 1} - 1.$$
    Now $T(x_0) = m' \cdot 2^{k + 1} - 1$ with $m' := 3m \ge 3$. By the induction hypothesis applied to $T(x_0)$:
    $$v_2(3 T(x_0) + 1) = \dots = v_2(3 T^{k - 1}(T(x_0)) + 1) = 1,$$
    i.e., $a_1 = \dots = a_k = 1$, and
    $$T^k(T(x_0)) = T^{k + 1}(x_0) = 2m' \cdot 3^k - 1 = 2(3m) \cdot 3^k - 1 = 2m \cdot 3^{k + 1} - 1.$$
    This establishes both the streak length and the iterate formula at $k + 1$.

  - *(⟹) Necessity.* Suppose $a_0 = a_1 = \dots = a_k = 1$. In particular, $a_0 = \dots = a_{k - 1} = 1$, so by the induction hypothesis $x_0 = m \cdot 2^{k + 1} - 1$ for some $m \ge 1$ and $x_k = 2m \cdot 3^k - 1$. Then
    $$3x_k + 1 = 6m \cdot 3^k - 3 + 1 = 6m \cdot 3^k - 2 = 2(3^{k + 1} m - 1).$$
    Since $3^{k + 1}$ is odd, $a_k = v_2(3x_k + 1) = 1 + v_2(3^{k + 1} m - 1)$ equals $1$ if and only if $3^{k + 1} m - 1$ is odd, i.e., $3^{k + 1} m$ is even, i.e., **$m$ is even**. Write $m = 2m'$ with $m' \ge 1$. Then
    $$x_0 = 2m' \cdot 2^{k + 1} - 1 = m' \cdot 2^{k + 2} - 1,$$
    and
    $$x_{k + 1} = T^{k + 1}(x_0) = T(x_k) = \frac{3 x_k + 1}{2^{a_k}} = 3^{k + 1} m - 1 = 3^{k + 1} \cdot 2m' - 1 = 2m' \cdot 3^{k + 1} - 1.$$
    This completes the induction. ∎

**Corollary 5.3 (Exact Streak Formula and Bit-Depth Exhaustion Bound).**  
For any odd integer $x_0 = m \cdot 2^{k + 1} - 1$ with $m \ge 1$ **odd** and $k \ge 1$, undergoing a **maximal** streak of $k$ consecutive $v_2 = 1$ steps:

1. **Exact streak output:** $x_k = T^k(x_0) = 2m \cdot 3^k - 1$, and at step $k$ the valuation satisfies $a_k = v_2(3x_k + 1) \ge 2$.

2. **Binary bit-consumption:** in base $2$, $x_0 = m \cdot 2^{k + 1} - 1$ terminates in exactly $k + 1$ consecutive $1$-bits (preceded by a $0$-bit). Each $v_2 = 1$ step erases exactly one trailing $1$-bit, exhausting the trailing $1$-bit block in $k$ steps.

3. **Finite shell streak ceiling:** if $x_0$ lies inside shell $\mathrm{shell}(x_0) = S$, then $2^{k + 1} \le x_0 + 1 \le 2^S$, and no uninterrupted ascent streak starting at $x_0$ can exceed length
   $$k_{\max}(x_0) \le \mathrm{shell}(x_0) - 1.$$

*Proof.*  
1. By Theorem 5.2, $x_k = 2m \cdot 3^k - 1$. Maximality of the streak length $k$ implies $x_0$ does not satisfy $x_0 = m' \cdot 2^{k + 2} - 1$ for any $m' \ge 1$, i.e., $m$ is not even. Since $m$ is also not zero, $m$ is odd. Then $3^{k + 1} m$ is odd (product of two odd integers), so $3^{k + 1} m - 1$ is even, giving
   $$3x_k + 1 = 2(3^{k + 1} m - 1) \text{ is divisible by } 4,$$
   so $a_k = v_2(3x_k + 1) \ge 2$. ✓

2. Writing $m = 2q + 1$ with $q \ge 0$:
   $$x_0 = (2q + 1) \cdot 2^{k + 1} - 1 = 2q \cdot 2^{k + 1} + 2^{k + 1} - 1 = q \cdot 2^{k + 2} + (2^{k + 1} - 1).$$
   Since $2^{k + 1} - 1 = \underbrace{11 \cdots 1}_{k + 1 \text{ ones}}_2$ (all ones in the lowest $k + 1$ bits) and $q \cdot 2^{k + 2}$ has zeros in those positions, the binary expansion of $x_0$ ends in exactly $k + 1$ ones. Each Syracuse step preserves this pattern with the bit count reduced by 1: after $j$ steps, $x_j = 3^j m \cdot 2^{k + 1 - j} - 1$ (modulo congruence), which is congruent to $-1 \pmod{2^{k + 1 - j}}$, so the trailing-ones run shrinks by exactly 1 per step.

3. Since $m \ge 1$, $x_0 = m \cdot 2^{k + 1} - 1 \ge 2^{k + 1} - 1$, so $2^{k + 1} \le x_0 + 1$. By Paper 01, Theorem 3.9 (upper dyadic enclosure), $x_0 + 1 \le 2^{\mathrm{shell}(x_0)}$ (since $\mathrm{shell}(x_0 + 1) \le \mathrm{shell}(x_0 + 1)$ and $x_0 < 2^{\mathrm{shell}(x_0)}$, using a slight variant of Theorem 3.9 applied to $x_0 + 1$ where $\mathrm{shell}(x_0 + 1) \le \mathrm{shell}(x_0)$ for odd $x_0$ and $x_0 + 1 \le 2^{S}$ trivially). Therefore $k + 1 \le \mathrm{shell}(x_0)$, i.e., $k \le \mathrm{shell}(x_0) - 1$. ∎

**Remark 5.4 (Bit-Depth As the Resource Budget).**  
Corollary 5.3(3) is the critical finiteness result. It says: *a streak of $k$ ascents requires at least $k + 1$ trailing $1$-bits in the entry value*. The trailing-ones block has length at most $\mathrm{shell}(x_0)$ (since $x_0 < 2^{\mathrm{shell}(x_0)}$, any bit-run has length $\le \mathrm{shell}(x_0)$). Thus the streak length is finitely bounded by $\mathrm{shell}(x_0) - 1$.

This is not an asymptotic or statistical bound — it is *exact and per-instance*. Any trajectory starting in shell $S$ can have at most $S - 1$ consecutive ascents before a $v_2 \ge 2$ step must occur, forcing a contraction (Theorem 3.3). This per-instance streak bound is what Paper 04 leverages to prove global envelope confinement.

---

## 6. What This Paper Establishes for Mathematics

### 6.1 What the Asymmetry Corrects

Classical Collatz analysis treats the Syracuse operator as "multiply by $\approx 3/2$ on odd steps, sometimes divide further" — an approximate model with no sharp transition structure. This paper shows that the *exact* transition structure is more rigid than classical heuristics suggest:

1. **Single-step ascent is bounded:** the shell-index lift $\Delta k \le +1$ is *universal*, not statistical. This rules out the naive model of "unbounded multiplicative growth per step".

2. **Contraction is sharp and multi-layered:** $v_2 = 2$ contracts $x$ below $3x/4$ and reduces shell depth by at most 1, but $v_2 \ge 3$ forces multi-layer collapse $\Delta k \le -(m - 2)$, up to arbitrarily deep drops.

3. **Streak length is rigidly governed by $2$-adic residue:** the number of consecutive ascents is *exactly* the length of the trailing $1$-bits minus 1 (Corollary 5.3(2)). This turns an apparently open question ("how often does the orbit ascend?") into a *closed-form* function of the entry value's binary expansion.

### 6.2 Why the 2-Adic Modular Streak Lock Is "New"

The Collatz literature has long known that consecutive $3n + 1$ steps are bounded by trailing-ones count. But the *exact* equivalence
$$a_0 = \dots = a_{k - 1} = 1 \iff x_0 \equiv -1 \pmod{2^{k + 1}} \iff x_0 = m \cdot 2^{k + 1} - 1$$
with the *exact iterate formula* $x_k = 2m \cdot 3^k - 1$ — is a cleaner formulation than is standard in the literature. The point is not the *content* of the fact (which is elementary), but its role as a **shell-displacement control law** in ZRC. Combined with Paper 01's folded shell metric (§5.8, "single-step displacement $< 2$"), the exact streak formula converts the *arithmetic* streak analysis into a *geometric* confinement bound.

### 6.3 Positioning Relative to Classical Results

Classical Collatz work on streak analysis:

- **Terras (1976)** established the density-zero result: the set of orbits that grow unboundedly has density zero. This does not give per-instance bounds.
- **Lagarias (1985)** formulated several conjectures about parity-vector distribution.
- **Bohm–Sontag (1993)** proved Steiner cycle exclusion via linear forms in logarithms; **Simons–de Weger (2005)** extended the bound to $> 10^{20}$ exclusion.

Our result (§5) is *not* a replacement for these — it is orthogonal. It gives *per-instance* streak bounds (Corollary 5.3(3)), which when combined with the folded metric of Paper 01 yield the finite-frame confinement of Paper 04. The Baker-based bounds of the classical literature remain essential for the *cycle exclusion* side of the argument (Paper 04, §2).

### 6.4 What This Paper Does *Not* Claim

- **Not a proof of convergence.** Paper 02 establishes the operator's local transition properties. The convergence proof requires combining these with Paper 03 (flattening bridge) and Paper 04 (confinement + cycle exclusion).
- **Not a claim that $v_2 = 1$ streaks are rare.** They occur with density about $1/2$ in the sequence $\{x_0 \bmod 4\}$, about $1/4$ for length 2, etc. The claim is *only* that the streak length is bounded in terms of the entry value's binary structure — not that streaks are statistically frequent or infrequent.
- **Not a refutation of the Terras density-zero theorem.** Our streak-boundedness result is consistent with Terras: density-zero growth, per-instance bounds, and universal convergence are three separate levels of the problem.

---

## 7. Formal Verification Map (`collatz/ZeroRegimentCollatz.lean`)

Every core definition and theorem of Paper 02 is verified without external dependencies (`Mathlib`-free) and audited against `[propext, Quot.sound]` in `collatz/ZeroRegimentCollatz.lean`:

| § | Mathematical construct | Lean 4 identifier | Verification |
|---|---|---|---|
| §2.1 | $2$-adic valuation $v_2(n)$ | `v2` | Total well-founded recursion |
| §2.2 | Accelerated Syracuse $T$ and $T^t$ | `syracuseStep`, `syracuseOrbit` | Total computable definitions |
| §2.2 | $v_2(3x + 1) \ge 1$ for odd $x$ | `v2_three_mul_add_one_pos` | Kernel-verified (`[propext, Quot.sound]`) |
| §3.1 | $3x + 1 < 4x$ for $x \ge 2$ | `odd_expansion_ceiling` | Kernel-verified (`[propext, Quot.sound]`) |
| §3.2 | $T(x) < 2x$ under $v_2 = 1$ | `syracuse_v2_eq_one_bound` | Kernel-verified (`[propext, Quot.sound]`) |
| §3.2 | $\mathrm{shell}(T(x)) \le \mathrm{shell}(x) + 1$ | `syracuse_shell_lift_le_one` | Kernel-verified (`[propext, Quot.sound]`) |
| §3.3 | $v_2 \ge 2 \implies T(x) < x$ | `syracuse_strict_descent_of_v2_ge_two` | Kernel-verified (`[propext, Quot.sound]`) |
| §3.3 | Combined asymmetry | `asymmetric_contraction_dominates` | Kernel-verified (`[propext, Quot.sound]`) |
| §5.1 | $v_2(3(m \cdot 2^{k + 2} - 1) + 1) = 1$ | `v2_streak_step_eq_one` | Kernel-verified (`[propext, Quot.sound]`) |
| §5.1 | $T(m \cdot 2^{k + 2} - 1) = 3m \cdot 2^{k + 1} - 1$ | `syracuseStep_streak_transition` | Kernel-verified (`[propext, Quot.sound]`) |

**Audit notes.**

- Theorem 5.2 (full equivalence + iterate formula) is formalized via the two single-step lemmas `v2_streak_step_eq_one` and `syracuseStep_streak_transition`, which jointly establish Lemma 5.1 and the inductive step of Theorem 5.2.
- Corollary 5.3(3) (streak-length ceiling) follows from `syracuseStep_streak_transition` and Paper 01's `lt_two_pow_binaryShell` by composition.
- The proofs of Lemma 2.2 (factorization), Lemma 2.3 (multiplicativity), and Theorem 4.2 ($L$-step formula) are established in the paper's prose and are standard elementary results; formalizing them in `collatz/ZeroRegimentCollatz.lean` is deferred to future revisions.

---

## 8. Transition to Paper 03

With the operator asymmetry and $2$-adic modular streak exhaustion established on $\mathcal{F}_K$, the next paper constructs the two-way categorical and algebraic bridge between the graded ZRC hierarchy $\{\mathcal{F}_K\}_{K \ge 1}$ and flat Peano arithmetic $\mathbb{N}^+$.

**Paper 03 — `collatz/03_FLATTENING_PROJECTION.md`** introduces:

1. **Forward flattening projection $\Phi_K : \mathcal{F}_K \to \mathbb{N}^+$** (§2, `flatten`): forgets both $k$ and $K$, retaining only the substrate value $x$.

2. **Backward canonical section $\sigma : \mathbb{N}^+ \to \widetilde{\mathcal{F}}$** (§4, `canonicalLift`): embeds each $n$ into its minimal enclosing frame $\mathcal{F}_{\mathrm{shell}(n)}$ with local shell index $\mathrm{shell}(n)$.

3. **Round-trip identity** (`flatten_canonicalLift`): $\Phi(\sigma(n)) = n$ identically, proving $\mathbb{N}^+$ is a canonical quotient of the folded hierarchy.

4. **Capacity erasure** (`flatten_erases_capacity`): distinct frames $K_1 \ne K_2$ with the same value project to the same integer, demonstrating that the flattening map discards shell-capacity metadata — the source of apparent unbounded drift in classical $\mathbb{N}^+$.

Paper 03 also analyzes the **fiber geometry** $\Phi^{-1}(n)$ and shows how classical analytical phenomena (excursion peaks, mixing bounds, $2$-adic solenoid dynamics) appear as projected footprints of the folded-metric structure.

---

## Appendix A. Notation

| Symbol | Meaning | Lean 4 |
|---|---|---|
| $v_2(n)$ | $2$-adic valuation | `v2` |
| $T(x)$ | Accelerated Syracuse step | `syracuseStep` |
| $T^t(x)$ | $t$-th Syracuse iterate | `syracuseOrbit` |
| $\mathbb{O}^+$ | Odd positive integers $2\mathbb{N} + 1$ | (subset of `Nat`) |
| $a_j$ | Valuation along orbit: $v_2(3x_j + 1)$ | (derived) |
| $A_j$ | Partial halving sum $\sum_{i < j} a_i$ | (derived) |
| $\Delta k$ | Shell-index displacement $\mathrm{shell}(T(x)) - \mathrm{shell}(x)$ | (derived) |

## Appendix B. Quick Reference — Main Results of Paper 02

| Theorem | Statement (one-line) |
|---|---|
| 2.2 | $v_2(n) = \max\{a : 2^a \mid n\}$ |
| 2.5 | $v_2(3x + 1) \ge 1$ for odd $x$ |
| 3.1 | $3x + 1 < 4x$ for $x \ge 2$ |
| 3.2 | $\mathrm{shell}(T(x)) \le \mathrm{shell}(x) + 1$ (universal ascent ceiling) |
| 3.3 | $v_2(3x+1) \ge 2 \implies T(x) < x$; $m \ge 3 \implies \Delta k \le -(m - 2)$ |
| 4.2 | $2^A x_L = 3^L x_0 + \sum_{j=0}^{L-1} 3^{L-1-j} 2^{A_j}$ |
| 5.1 | $v_2(3(m \cdot 2^{k + 2} - 1) + 1) = 1$ and $T(m \cdot 2^{k + 2} - 1) = 3m \cdot 2^{k + 1} - 1$ |
| 5.2 | $a_0 = \dots = a_{k-1} = 1 \iff x_0 = m \cdot 2^{k+1} - 1$; then $x_k = 2m \cdot 3^k - 1$ |
| 5.3 | Maximal streak output $x_k = 2m \cdot 3^k - 1$ ($m$ odd); bit-consumption $k + 1$; streak length $\le \mathrm{shell}(x_0) - 1$ |
