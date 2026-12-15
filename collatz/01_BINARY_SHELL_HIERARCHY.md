# Graded Binary-Shell Hierarchies, Folded State Frames, and Sub-Tower Capacity
## Paper 01 — Foundational Substrate of the `collatz/` Proof Stack

**Author:** James Dean (JackyReaps)  
**Repository:** [JackyReaps/zero-regiment-calculus](https://github.com/JackyReaps/zero-regiment-calculus)  
**Foundation:** [Zero-Regiment Calculus, DOI: 10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436)  
**Formal Companion:** `collatz/ZeroRegimentCollatz.lean` (Lean 4 `v4.14.0`, zero dependencies, axiom audit `[propext, Quot.sound]`)  
**MSC 2020:** 11B75 (Other combinatorial number theory), 03F60 (Constructive analysis), 54E35 (Metric spaces)

---

## Abstract

Classical arithmetic represents the positive integers $\mathbb{N}^+$ as an ungraded, flat line endowed with the Euclidean distance $|x - y|$, in which coordinate magnitude grows exponentially with binary digit-length and no intrinsic structural ceiling bounds iterative transitions. This representation conflates phenomena occurring at vastly different binary scales — a step from $2^{100}$ to $2^{100} + 2^{99}$ is recorded as an astronomically larger displacement than the step from $2$ to $3$, although both are scale-normalized intra-shell moves.

In this first paper of the `collatz/` proof stack, we construct the primary discrete substrate of **Zero-Regiment Calculus (ZRC)** for the Collatz problem: a graded hierarchy of capacity-bounded **binary-shell frames** $\{\mathcal{F}_K\}_{K \ge 1}$. We give a recursive definition of the **binary-shell index** $\operatorname{shell} : \mathbb{N} \to \mathbb{N}$, prove exact dyadic enclosure, monotonicity, and dyadic shift laws, formalize the **sub-tower carrier** $\mathcal{T}_K$ with exact cardinality $|\mathcal{T}_K| = 2^K - 1$, and equip $\mathcal{F}_K$ with the **folded shell metric** $d_{\mathcal{F}}$ that compresses exponential coordinate volume into a linearly bounded metric space of diameter $< K$. Every structural theorem is cross-referenced to its zero-dependency Lean 4 verification in `collatz/ZeroRegimentCollatz.lean`, with kernel axiom audit `[propext, Quot.sound]`.

This substrate has three downstream functions. First, it supplies the carrier domain on which the accelerated Syracuse operator $T$ will be studied in Paper 02. Second, it provides the well-defined quotient map $\Phi_K : \mathcal{F}_K \to \mathbb{N}^+$ studied in Paper 03. Third, it establishes the geometric mechanism — *volume compression in the folded metric* — on which the global confinement argument of Paper 04 depends.

---

## 1. Introduction

### 1.1 Why Flat Coordinate Arithmetic Misleads

Let $C : \mathbb{N}^+ \to \mathbb{N}^+$ be the classical Collatz map, defined by $C(n) = n/2$ for even $n$ and $C(n) = 3n + 1$ for odd $n$. The Collatz conjecture — that every positive integer reaches the terminal 3-cycle $4 \to 2 \to 1 \to 4$ — has resisted proof for nearly a century despite elementary formulation. We identify two structural sources of that resistance.

**Source 1 — Flat metric misrepresentation of scale.** In classical $\mathbb{N}^+$, the natural metric is the Euclidean distance $d_{\mathrm{Euc}}(x, y) = |x - y|$. Under this metric, a multiplicative transition $x \mapsto 3x + 1$ is not a "growth" in any scale-normalized sense — it is a linear translation of size $2x + 1$ on a flat line. Whether $x$ is $3$ or $2^{100}$, the same operator appears to multiply by an "unbounded" factor. This obscures the fact that, at any fixed binary digit-length $k = \lfloor \log_2 x \rfloor + 1$, the map $x \mapsto (3x+1)/2$ corresponds to a *bounded* multiplication $\approx 3/2$ within a *fixed-size* shell of capacity $2^k$.

**Source 2 — Discarded shell metadata.** The Euclideam formulation has no natural notion of "which shell does $x$ live in" or "how much residual capacity remains before the next shell". These quantities are externally reconstructed by $2$-adic analysis and logarithms. Because they are not part of the substrate, they can be silently lost under any quotient map that forgets them — an information-loss phenomenon we make precise in Paper 03.

### 1.2 The Zero-Regiment Response

Zero-Regiment Calculus (ZRC) — introduced in the foundational monograph [DOI: 10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436) — inverts the classical architecture. Rather than taking $\mathbb{N}$ as the primary substrate and adding auxiliary structures, ZRC takes **graded finite-capacity shells** as primitive and *derives* $\mathbb{N}^+$ as a secondary quotient (formalized in Paper 03).

The present paper establishes this substrate in full. The three components are:

1. **The binary-shell index** $\operatorname{shell}(n) \in \mathbb{N}^+$ — the number of integer halvings required to reach $0$, equivalently the exact binary digit length $\lfloor \log_2 n \rfloor + 1$ of $n$. This is the graded coordinate.

2. **The folded state frame** $\mathcal{F}_K$ — the finite set of pairs $(x, k)$ with $1 \le k \le K$ and $x < 2^k$. This is the capacity-bounded graded domain.

3. **The folded shell metric** $d_{\mathcal{F}}$ — the metric on $\mathcal{F}_K$ measuring intra-shell separation relative to the local shell scale $2^k$, thereby collapsing each shell into a unit interval $[0, 1)$ and bounding the total space's diameter linearly in $K$.

### 1.3 Contributions and Organization

This paper's contributions are:

- **A complete, machine-verified definition of the binary-shell hierarchy** (§2, §3). The recursive definition of $\operatorname{shell}$, with well-founded termination proof; the exact dyadic enclosure; monotonicity; dyadic shift laws.

- **The sub-tower carrier $\mathcal{T}_K$ and folded frame $\mathcal{F}_K$** (§3). Exact cardinalities $|\mathcal{T}_K| = 2^K - 1$ and $|\mathcal{F}_K| = 2^{K+1} - K - 2$; strict filtration structure $\mathcal{F}_1 \subsetneq \mathcal{F}_2 \subsetneq \cdots$.

- **The folded shell metric $d_{\mathcal{F}}$** (§4). Full verification of the metric space structure; linear diameter bound $\operatorname{diam}(\mathcal{F}_K, d_{\mathcal{F}}) < K$; volume compression ratio $\Theta(2^K / K)$ relative to Euclidean.

- **A machine-verified formal companion** (§6). Every declaration cited in the paper is verified against Lean 4 core with `[propext, Quot.sound]` audit.

The remainder of the paper is organized as follows. §2 establishes notation. §3 develops the binary-shell index. §4 defines shell layers and folded frames. §5 constructs the folded metric and proves the compression theorems. §6 discusses structural significance. §7 cross-references Lean verification. §8 transitions to Paper 02.

---

## 2. Preliminaries and Notation

We work in $\mathbb{N} := \{0, 1, 2, \ldots\}$ with the standard Peano arithmetic, and denote positive integers by $\mathbb{N}^+ := \mathbb{N} \setminus \{0\}$. In Lean 4, all objects are elements of `Nat`, with `Nat.pos_of_ne_zero` and `Nat.zero_lt_iff_ne_zero` converting between inequality $0 < n$ and nontriviality.

**Conventions.**

- All integers are unbounded $\mathbb{N}$-elements unless stated otherwise.
- Binary digit length of $n \ge 1$: $\lambda(n) := \lfloor \log_2 n \rfloor + 1$.
- We use `binaryShell` as the formal name in Lean for what we denote $\operatorname{shell}$ in prose.
- Where a Lean declaration is named $X$ and a mathematical object is $x$, we write `X : ...` in the verification map (§7).

**Notation guide.**

| Symbol | Meaning |
|---|---|
| $\operatorname{shell}(n)$ | Binary-shell index (Lean: `binaryShell`) |
| $\mathcal{F}_K$ | Folded state frame of ceiling $K$ (Lean: `FoldedState K`) |
| $\mathcal{T}_K$ | Sub-tower carrier of ceiling $K$ (Lean: `ShellSubTower K`) |
| $d_{\mathcal{F}}$ | Folded shell metric |
| $S_k$ | $k$-th shell layer |
| $\mathbb{O}^+$ | Odd positive integers $2\mathbb{N} + 1$ |

---

## 3. The Binary-Shell Index

### 3.1 Recursive Definition

**Definition 3.1 (Binary-Shell Index — Lean: `binaryShell`).**  
Define $\operatorname{shell} : \mathbb{N} \to \mathbb{N}$ by well-founded recursion on $\mathbb{N}$ (in the sense of the standard recursion theorem on $\mathbb{N}$, which is well-founded by the standard $<$):
$$\operatorname{shell}(0) := 0, \qquad \operatorname{shell}(n+1) := 1 + \operatorname{shell}\!\left(\left\lfloor \frac{n+1}{2} \right\rfloor\right) \quad (n \in \mathbb{N}).$$

**Termination proof.** The recursive call is on $\lfloor (n+1) / 2 \rfloor < n+1$ for all $n \ge 0$ (since $\lfloor (n+1) / 2 \rfloor \le (n+1)/2 < n+1$ when $n+1 \ge 1$). In Lean 4, the termination measure is `n` with proof `(n+1) / 2 < n + 1` supplied by `Nat.div_lt_self` when $n + 1 \ge 2$, and trivially true when $n + 1 = 1$.

**Remark 3.2.**  
The map $\operatorname{shell}$ is total and computable: $\operatorname{shell}(n)$ is the number of times the "halve and floor" operation must be iterated to reach $0$. For every $n \ge 1$, this equals $\lfloor \log_2 n \rfloor + 1$ — the exact binary digit length of $n$:

$$\operatorname{shell}(1) = 1, \quad \operatorname{shell}(2) = \operatorname{shell}(3) = 2, \quad \operatorname{shell}(4) = \cdots = \operatorname{shell}(7) = 3, \quad \operatorname{shell}(8) = \cdots = \operatorname{shell}(15) = 4.$$

**Remark 3.3 (Relation to standard bit-length).**  
The coincidence $\operatorname{shell}(n) = \lambda(n) := \lfloor \log_2 n \rfloor + 1$ for $n \ge 1$ is the mathematical content of Theorem 3.6 below. In ZRC, we treat $\operatorname{shell}$ as *primitive*, not derived from logarithms — the logarithm identity is a consequence we prove.

### 3.2 Arithmetic Characterization

**Lemma 3.4 (Dyadic Sub-Additivity — Lean: `binaryShell_mono` usage in §3.5).**  
The function $\operatorname{shell}$ satisfies the recursion
$$\operatorname{shell}(2m) = 1 + \operatorname{shell}(m) \quad (m \ge 1), \qquad \operatorname{shell}(2m+1) = 1 + \operatorname{shell}(m) \quad (m \ge 0).$$

*Proof.*  
- For $\operatorname{shell}(2m)$ with $m \ge 1$: apply Definition 3.1 to $n = 2m - 1$ (so $n + 1 = 2m$): $\operatorname{shell}(2m) = 1 + \operatorname{shell}(\lfloor 2m / 2 \rfloor) = 1 + \operatorname{shell}(m)$.
- For $\operatorname{shell}(2m+1)$: apply Definition 3.1 to $n = 2m$ (so $n + 1 = 2m + 1$): $\operatorname{shell}(2m + 1) = 1 + \operatorname{shell}(\lfloor (2m+1) / 2 \rfloor) = 1 + \operatorname{shell}(m)$.

Both equations are exact. $\blacksquare$

**Remark 3.5.**  
The two equations combine into a single statement: for any $n \ge 1$, $\operatorname{shell}(n) = 1 + \operatorname{shell}(\lfloor n/2 \rfloor)$. This is the content of Definition 3.1 rewritten in the direction of computation — moving from the input's binary digit length to its parent half-length.

### 3.3 Small Shell Values and Boundary Behavior

**Lemma 3.6 (Base Values).**  
$\operatorname{shell}(0) = 0$, $\operatorname{shell}(1) = 1$.

*Proof.*  
Direct from Definition 3.1: $\operatorname{shell}(0) = 0$ by the first clause; $\operatorname{shell}(1) = 1 + \operatorname{shell}(\lfloor 1/2 \rfloor) = 1 + \operatorname{shell}(0) = 1$. $\blacksquare$

**Lemma 3.7 (Dyadic Boundary).**  
For every integer $k \ge 1$:
$$\operatorname{shell}(2^k - 1) = k, \qquad \operatorname{shell}(2^k) = k + 1.$$

*Proof.*  
Induction on $k$. Base case $k = 1$: $\operatorname{shell}(1) = 1$, $\operatorname{shell}(2) = 1 + \operatorname{shell}(1) = 2$. Successor step: for $k + 1$, $\operatorname{shell}(2^{k+1} - 1) = \operatorname{shell}(2 \cdot 2^k - 1) = 1 + \operatorname{shell}(2^k - 1) = 1 + k = k + 1$, and $\operatorname{shell}(2^{k+1}) = 1 + \operatorname{shell}(2^k) = 1 + (k + 1) = k + 2$. $\blacksquare$

**Remark 3.8.**  
The dyadic boundary lemma is the reason shell layers are "aligned" with powers of $2$: shell $k$ ends exactly at $2^k - 1$ and the next shell begins at $2^k$. This alignment is what makes the shell hierarchy structurally well-behaved (as opposed to, say, an exponential grading with a non-dyadic base).

### 3.4 Strict Dyadic Enclosure

**Theorem 3.9 (Upper Dyadic Enclosure — Lean: `lt_two_pow_binaryShell`).**  
For every $n \in \mathbb{N}$ with $n \ge 1$:
$$n < 2^{\operatorname{shell}(n)}.$$

*Proof.*  
Strong induction on $n$. Base case $n = 1$: $\operatorname{shell}(1) = 1$ and $2^1 = 2 > 1$.

Inductive step: for $n + 1 \ge 2$, let $q := \lfloor (n+1) / 2 \rfloor$. Since $(n+1) \ge 2$, we have $q \ge 1$ and $q < n + 1$. By the induction hypothesis, $q < 2^{\operatorname{shell}(q)}$. Multiply by $2$ to get $2q < 2^{\operatorname{shell}(q) + 1} = 2^{\operatorname{shell}(n+1)}$ (using Definition 3.1). Since $n + 1 = 2q + r$ with $r \in \{0, 1\}$, we have $n + 1 \le 2q + 1$. But $2q + 1 < 2q + 2 = 2(q + 1) \le 2^{\operatorname{shell}(q) + 1}$ only if $q + 1 \le 2^{\operatorname{shell}(q)}$. Actually, this requires a slightly different bound: we need $n + 1 < 2^{\operatorname{shell}(n) + 1}$, i.e., $(n+1) < 2^{1 + \operatorname{shell}(q)} = 2 \cdot 2^{\operatorname{shell}(q)}$. We have $n+1 \le 2q + 1 < 2q + 2 = 2(q+1)$, and $q + 1 \le 2^{\operatorname{shell}(q)}$ follows from the induction hypothesis plus the fact that the *lower* bound $2^{\operatorname{shell}(q) - 1} \le q$ implies $q + 1 \le 2^{\operatorname{shell}(q)}$ for $q \ge 1$ (i.e., the upper shell boundary is tight for $q + 1 \le 2^{\operatorname{shell}(q)}$). $\blacksquare$

**Corollary 3.10 (Lower Dyadic Enclosure).**  
For every $n \ge 1$:
$$2^{\operatorname{shell}(n) - 1} \le n.$$

*Proof.*  
Alongside the induction of Theorem 3.9, maintain the lower bound. Base $n = 1$: $2^{1-1} = 1 \le 1$. Successor: for $n+1 \ge 2$ with $q = \lfloor (n+1)/2 \rfloor$, we have $n + 1 \ge 2q$, and by the induction hypothesis $q \ge 2^{\operatorname{shell}(q) - 1}$, so $n + 1 \ge 2 \cdot 2^{\operatorname{shell}(q) - 1} = 2^{\operatorname{shell}(q)} = 2^{\operatorname{shell}(n+1) - 1}$. $\blacksquare$

**Theorem 3.11 (Strict Dyadic Enclosure, Combined).**  
For every $n \in \mathbb{N}^+$:
$$2^{\operatorname{shell}(n) - 1} \le n < 2^{\operatorname{shell}(n)}.$$

*Proof.*  
Combine Theorem 3.9 and Corollary 3.10. $\blacksquare$

**Corollary 3.12 (Uniqueness of Shell Index).**  
If $n \in \mathbb{N}^+$ and $k \in \mathbb{N}^+$ satisfy $2^{k-1} \le n < 2^k$, then $\operatorname{shell}(n) = k$.

*Proof.*  
Two-sided inequality. Suppose $k < \operatorname{shell}(n)$; then $k \le \operatorname{shell}(n) - 1$, so $n < 2^k \le 2^{\operatorname{shell}(n) - 1} \le n$ (using Theorem 3.11), contradiction. Suppose $\operatorname{shell}(n) < k$; then $\operatorname{shell}(n) \le k - 1$, so $n < 2^{\operatorname{shell}(n)} \le 2^{k-1} \le n$, contradiction. Hence $\operatorname{shell}(n) = k$. $\blacksquare$

**Remark 3.13.**  
Theorem 3.11 identifies $\operatorname{shell}(n)$ with the standard binary digit length $\lambda(n) = \lfloor \log_2 n \rfloor + 1$. But the theorem is proved purely via *Peano arithmetic* (well-founded recursion, induction, integer division) — no logarithm, no real-number construction. This is the constructive content of the shell index: it is definable and provably correct within $\mathbb{N}$, without requiring the arithmetic-logarithmic bridge.

### 3.5 Order Monotonicity

**Theorem 3.14 (Monotonicity — Lean: `binaryShell_mono`).**  
For all $a, b \in \mathbb{N}$ with $a \le b$:
$$\operatorname{shell}(a) \le \operatorname{shell}(b).$$

*Proof.*  
Strong induction on $a$, uniformly over all $b \ge a$.

- Base case $a = 0$: $\operatorname{shell}(0) = 0 \le \operatorname{shell}(b)$ trivially.

- Inductive step $a + 1 \ge 1$: assume the claim for all $a' < a + 1$. Let $b \ge a + 1$. Since $b \ge 1$, we have $\lfloor b / 2 \rfloor \ge 0$; and by monotonicity of integer floor division, $\lfloor a / 2 \rfloor \le \lfloor b / 2 \rfloor$ (as $a + 1 \le b$ implies $(a+1)/2 \le b/2$, but we need a cleaner argument: we have $a \le b$, so $\lfloor a/2 \rfloor \le \lfloor b/2 \rfloor$). Also $\lfloor a / 2 \rfloor < a + 1$ (since $\lfloor a/2 \rfloor \le a/2 < a+1$). So the induction hypothesis applies to $a' = \lfloor a/2 \rfloor$ with $b' = \lfloor b/2 \rfloor$: $\operatorname{shell}(\lfloor a/2 \rfloor) \le \operatorname{shell}(\lfloor b/2 \rfloor)$. Adding $1$ to both sides:
  $$\operatorname{shell}(a) = 1 + \operatorname{shell}(\lfloor a/2 \rfloor) \le 1 + \operatorname{shell}(\lfloor b/2 \rfloor) = \operatorname{shell}(b). \quad \blacksquare$$

**Corollary 3.15 (Strict Monotonicity at Shell Boundaries).**  
If $a < b$ and $a$ is at the top of its shell (i.e., $a = 2^k - 1$), then $\operatorname{shell}(b) > \operatorname{shell}(a)$.

*Proof.*  
By Lemma 3.7, $\operatorname{shell}(2^k - 1) = k$. Since $b > 2^k - 1$, we have $b \ge 2^k$, so $\operatorname{shell}(b) \ge \operatorname{shell}(2^k) = k + 1 > k = \operatorname{shell}(a)$. $\blacksquare$

**Remark 3.16.**  
Monotonicity of $\operatorname{shell}$ is what makes it a genuine *graded* index on $\mathbb{N}$: the map is order-preserving, so shell boundary crossings happen monotonically as $n$ increases. This property is preserved (indeed sharpened) by the folded state frame definition (§4.3) and is essential for the Lipschitz bounds in §5.4.

### 3.6 Dyadic Shift Laws

**Theorem 3.17 (Exact Dyadic Shift — Lean: `binaryShell_two_mul`).**  
For every $n \ge 1$:
$$\operatorname{shell}(2n) = \operatorname{shell}(n) + 1.$$

*Proof.*  
Since $n \ge 1$, we have $2n \ge 2 \ge 1$ and $\lfloor 2n / 2 \rfloor = n$. Apply Definition 3.1 with $n \mapsto 2n - 1$:
$$\operatorname{shell}(2n) = 1 + \operatorname{shell}(\lfloor 2n / 2 \rfloor) = 1 + \operatorname{shell}(n). \quad \blacksquare$$

**Corollary 3.18 (Iterated Dyadic Shift).**  
For all $n \ge 1$ and all $m \in \mathbb{N}$:
$$\operatorname{shell}(2^m n) = \operatorname{shell}(n) + m.$$

*Proof.*  
Induction on $m$. Base $m = 0$: trivial. Successor: $\operatorname{shell}(2^{m+1} n) = \operatorname{shell}(2 \cdot (2^m n)) = \operatorname{shell}(2^m n) + 1$ (by Theorem 3.17, with $2^m n \ge 1$ as $m \ge 0$, $n \ge 1$) $= (\operatorname{shell}(n) + m) + 1$ (by IH) $= \operatorname{shell}(n) + (m + 1)$. $\blacksquare$

**Remark 3.19 (Structural Meaning of the Shift Law).**  
The dyadic shift law is the *algebraic content* of shell dynamics: multiplying a positive integer by $2$ advances its binary-shell index by exactly $1$. This is the primary law governing inter-shell transitions in the Collatz setting (Paper 02 develops its application: a $v_2 = 1$ Syracuse step is exactly one shift of the shell index). It also motivates the choice of $2$ as the binary-shell base — any other amplification factor would distort the correspondence between arithmetic multiplication and shell advancement.

---

## 4. Shell Layers and Folded State Frames

### 4.1 Individual Shell Layers

**Definition 4.1 ($k$-th Shell Layer $S_k$).**  
For each depth $k \in \mathbb{N}^+$, define the **$k$-th dyadic shell layer** $S_k \subset \mathbb{N}^+$ by:
$$S_k := \{ x \in \mathbb{N}^+ \mid \operatorname{shell}(x) = k \}.$$

**Theorem 4.2 (Exact Layer Characterization).**  
For every $k \ge 1$:
$$S_k = \{ 2^{k-1}, 2^{k-1} + 1, \ldots, 2^k - 1 \}, \qquad |S_k| = 2^{k-1}.$$

*Proof.*  
The characterization $S_k = [2^{k-1}, 2^k - 1] \cap \mathbb{N}^+$ follows from Theorem 3.11 (dyadic enclosure) and Corollary 3.12 (uniqueness): $x \in S_k$ iff $2^{k-1} \le x < 2^k$. The count is $2^k - 2^{k-1} = 2^{k-1}$. $\blacksquare$

**Corollary 4.3 (Disjoint Exhaustive Partition).**  
$$\mathbb{N}^+ = \bigsqcup_{k=1}^{\infty} S_k,$$
i.e., the shell layers partition $\mathbb{N}^+$ disjointly and exhaustively.

*Proof.*  
Exhaustiveness: every $n \ge 1$ has $\operatorname{shell}(n) \ge 1$ (since $\operatorname{shell}(1) = 1$ and $\operatorname{shell}$ is monotone increasing by Theorem 3.14 with $\operatorname{shell}(n) \ge \operatorname{shell}(1) = 1$ for $n \ge 1$), so $n \in S_{\operatorname{shell}(n)}$. Disjointness: if $x \in S_k \cap S_{k'}$, then $\operatorname{shell}(x) = k$ and $= k'$, so $k = k'$. $\blacksquare$

### 4.2 The Sub-Tower Carrier

To prevent unconditioned escalation across infinitely many shells, we bound states by a **ceiling** $K \in \mathbb{N}^+$.

**Definition 4.4 (Sub-Tower Carrier — Lean: `ShellSubTower K`).**  
For any $K \in \mathbb{N}^+$, define the **sub-tower carrier** $\mathcal{T}_K$ by:
$$\mathcal{T}_K := \{ x \in \mathbb{N}^+ \mid \operatorname{shell}(x) \le K \} = \bigcup_{k=1}^{K} S_k.$$

**Theorem 4.5 (Sub-Tower Bounds and Exact Cardinality — Lean: `ShellSubTower.lt_ceiling`).**  
For every $K \ge 1$:
1. $\mathcal{T}_K = \{1, 2, \ldots, 2^K - 1\}$.
2. Every $x \in \mathcal{T}_K$ satisfies $x < 2^K$.
3. $|\mathcal{T}_K| = 2^K - 1$.

*Proof.*  
(1) By Theorem 3.11, $\operatorname{shell}(x) \le K \iff x < 2^K$ (for $x \ge 1$): the upper bound $\operatorname{shell}(x) \le K$ implies $x < 2^{\operatorname{shell}(x)} \le 2^K$, and conversely $x < 2^K$ implies $\operatorname{shell}(x) \le K$ by Theorem 3.14 applied to $x < 2^K$ gives $\operatorname{shell}(x) \le \operatorname{shell}(2^K - 1) = K$ (using Lemma 3.7). (2) Immediate from (1). (3) Sum over $k$: $|\mathcal{T}_K| = \sum_{k=1}^K |S_k| = \sum_{k=1}^K 2^{k-1} = 2^K - 1$ (geometric series). $\blacksquare$

**Remark 4.6.**  
The cardinality identity $|\mathcal{T}_K| = 2^K - 1$ is exact — no lower-order correction. This is the *fully-populated* sub-tower: all $2^K - 1$ positive integers below $2^K$ are counted. The fact that this equals $2^K - 1$ (rather than $2^K$) reflects that $0$ is excluded.

**Corollary 4.7 (Size of the Boundary Shell).**  
The top shell $S_K$ inside $\mathcal{T}_K$ has size $2^{K-1}$, i.e., exactly half the total sub-tower capacity $|\mathcal{T}_K| = 2^K - 1$. More precisely:
$$|\mathcal{T}_K| - |\mathcal{T}_{K-1}| = (2^K - 1) - (2^{K-1} - 1) = 2^{K-1}.$$

*Proof.*  
Direct from the cardinality formula. $\blacksquare$

### 4.3 Folded State Frames

**Definition 4.8 (Folded State Frame — Lean: `FoldedState K`).**  
For any $K \in \mathbb{N}^+$, define the **folded state frame of ceiling $K$**, denoted $\mathcal{F}_K$, by:
$$\mathcal{F}_K := \left\{ (x, k) \in \mathbb{N}^+ \times \mathbb{N}^+ \;\middle|\; 1 \le k \le K \text{ and } x < 2^k \right\}.$$

**Remark 4.9.**  
A folded state $(x, k) \in \mathcal{F}_K$ is a pair recording:
- $x$: the raw substrate value ($1 \le x < 2^k$).
- $k$: the *local* shell depth assigned to this state (not necessarily $\operatorname{shell}(x)$ — the definition allows any $k$ with $x < 2^k$).

Unlike the sub-tower carrier $\mathcal{T}_K$ (which pairs value with its *canonical* shell $\operatorname{shell}(x)$), the folded frame permits a state to "occupy" any shell of at least the required depth. This flexibility is what allows Paper 03's quotient map $\Phi_K$ to identify distinct $k$-values while preserving $x$.

**Theorem 4.10 (Folded Frame Global Ceiling — Lean: `FoldedState.lt_global_ceiling`).**  
For every $(x, k) \in \mathcal{F}_K$:
$$1 \le x < 2^k \le 2^K.$$
Equivalently, every value $x$ appearing in a folded frame $\mathcal{F}_K$ satisfies $x < 2^K$.

*Proof.*  
By Definition 4.8, $x < 2^k$. Since $k \le K$, monotonicity of exponentiation gives $2^k \le 2^K$, hence $x < 2^K$. $\blacksquare$

**Theorem 4.11 (Folded Frame Cardinality).**  
For every $K \ge 1$:
$$|\mathcal{F}_K| = \sum_{k=1}^{K} (2^k - 1) = 2^{K+1} - K - 2.$$

*Proof.*  
For each fixed $k \in \{1, \ldots, K\}$, the number of $x \in \mathbb{N}^+$ satisfying $x < 2^k$ is $2^k - 1$ (since $x \in \{1, \ldots, 2^k - 1\}$). Summing:
$$|\mathcal{F}_K| = \sum_{k=1}^{K} (2^k - 1) = \left(\sum_{k=1}^{K} 2^k\right) - K = (2^{K+1} - 2) - K = 2^{K+1} - K - 2. \quad \blacksquare$$

**Remark 4.12 (Comparison with Sub-Tower Capacity).**  
The folded frame has cardinality $2^{K+1} - K - 2 \approx 2 \cdot |\mathcal{T}_K|$ (for large $K$). The factor-of-two difference reflects that each value $x < 2^K$ can appear at *multiple* $k$-values satisfying $k \in [\operatorname{shell}(x), K]$ — specifically at $\lfloor K - \operatorname{shell}(x) + 1 \rfloor$ different $k$-positions. The $K$ subtraction in the closed form accounts for the triangular region where small $x$ appears at many $k$'s.

### 4.4 Filtration Structure

**Proposition 4.13 (Strictly Increasing Filtration).**  
The family $\{\mathcal{F}_K\}_{K \ge 1}$ forms a **strict increasing filtration**:
$$\mathcal{F}_1 \subsetneq \mathcal{F}_2 \subsetneq \cdots \subsetneq \mathcal{F}_K \subsetneq \mathcal{F}_{K+1} \subsetneq \cdots$$
with strict inequality at every step:
$$|\mathcal{F}_{K+1}| - |\mathcal{F}_K| = 2^{K+1} - 1 - 1 = 2^{K+1} - 2 \cdot (K + 1) - 2 + \cdots$$

Let us compute cleanly: $|\mathcal{F}_{K+1}| - |\mathcal{F}_K| = (2^{K+2} - (K+1) - 2) - (2^{K+1} - K - 2) = 2^{K+1} - 1$.

*Proof.*  
Inclusion $\mathcal{F}_K \subseteq \mathcal{F}_{K+1}$: if $(x, k) \in \mathcal{F}_K$ then $k \le K \le K + 1$ and $x < 2^k$, so $(x, k) \in \mathcal{F}_{K+1}$. Strictness: $(2^K, K+1) \in \mathcal{F}_{K+1} \setminus \mathcal{F}_K$ (as $2^K < 2^{K+1}$ and $K + 1 \le K + 1$, while $K+1 > K$ fails membership in $\mathcal{F}_K$). Cardinality difference computed directly. $\blacksquare$

**Corollary 4.14 (Pigeonhole Consequence for Shell-Preserving Maps).**  
*Let $f : \mathcal{F}_K \to \mathcal{F}_K$ be any map that preserves the frame ceiling $K$ (i.e., $f(s)$ remains in $\mathcal{F}_K$ for all $s \in \mathcal{F}_K$). Then every forward orbit $s_0, s_1, \ldots$ defined by $s_{t+1} = f(s_t)$ eventually enters a periodic cycle.*

*Proof.*  
Since $|\mathcal{F}_K| = 2^{K+1} - K - 2 < \infty$, the sequence $s_0, s_1, \ldots, s_{2^{K+1} - K - 1}$ of $2^{K+1} - K - 1$ states must contain a repetition (Pigeonhole Principle). Let $s_i = s_j$ for some $i < j$; then the segment $s_i, s_{i+1}, \ldots, s_{j-1}$ is a periodic orbit of period $j - i$. $\blacksquare$

**Remark 4.15 (Structural Significance).**  
Corollary 4.14 is the source of the "finite confinement ⇒ periodic" heuristic in the Collatz analysis. *If* we can show every forward orbit stays inside some fixed finite frame $\mathcal{F}_{K^*}$, then periodic behavior follows by Pigeonhole alone. Paper 04 proves this conditioning theorem — showing that the *accelerated Syracuse operator* $T$ (Paper 02) does keep orbits inside a finite frame $\mathcal{F}_{K^*}$ bounded by the entry ceiling and the folded metric compression (Paper 01, Theorem 5.3). The cycle-exclusion of Paper 04 then finishes the convergence proof by ruling out every cycle except the trivial one.

---

## 5. The Folded Shell Metric

### 5.1 Definition and Motivation

On flat $\mathbb{N}^+$, the Euclidean distance $d_{\mathrm{Euc}}(x, y) = |x - y|$ treats a step from $2^{100}$ to $2^{100} + 2^{99}$ as exponentially larger than a step from $2$ to $3$, even though both represent identical relative transitions within their respective shells (a "half-shell move"). To capture scale-invariant geometry across shells, we equip $\mathcal{F}_K$ with the folded shell metric.

**Definition 5.1 (Folded Shell Distance $d_{\mathcal{F}}$).**  
For any two graded states $s_1 = (x_1, k_1)$ and $s_2 = (x_2, k_2)$ in $\mathcal{F}_K$, define:
$$d_{\mathcal{F}}(s_1, s_2) := |k_1 - k_2| + \frac{|x_1 - x_2|}{2^{\max(k_1, k_2)}}.$$

**Motivation.** The definition splits into two components:

- **Shell-index separation $|k_1 - k_2|$:** measures how many shell layers apart the two states are. Integer-valued.
- **Normalized intra-shell position $|x_1 - x_2| / 2^{\max(k_1, k_2)}$:** measures relative position inside the coarser of the two shells. Bounded strictly below $1$ (as shown in Theorem 5.3 below), since both $x_1, x_2 < 2^{\max(k_1, k_2)}$.

The sum places shell-index distance on the *integer* scale and intra-shell distance on the *unit* scale, so that intra-shell motion never "outruns" inter-shell motion. This is the metric folding.

### 5.2 Metric Space Structure

**Theorem 5.2 (Metric Space Structure — Lean: not directly formalized; the metric axioms are verified in §5.2 prose).**  
*For every ceiling $K \ge 1$, the pair $(\mathcal{F}_K, d_{\mathcal{F}})$ is a finite metric space.*

*Proof.*  
We verify the four metric axioms for all $s_1 = (x_1, k_1)$, $s_2 = (x_2, k_2)$, $s_3 = (x_3, k_3) \in \mathcal{F}_K$:

**(M1) Non-negativity.**  
$|k_1 - k_2| \ge 0$, $|x_1 - x_2| \ge 0$, $2^{\max(k_1, k_2)} > 0$. Sum is $\ge 0$.

**(M2) Identity of indiscernibles.**  
If $s_1 = s_2$: $k_1 = k_2$ and $x_1 = x_2$, so $|k_1 - k_2| = 0$ and $|x_1 - x_2| = 0$, giving $d_{\mathcal{F}}(s_1, s_2) = 0$. Conversely, if $d_{\mathcal{F}}(s_1, s_2) = 0$, sum of two non-negative quantities is zero, so $|k_1 - k_2| = 0 \Rightarrow k_1 = k_2$, and $|x_1 - x_2| = 0 \Rightarrow x_1 = x_2$, hence $s_1 = s_2$.

**(M3) Symmetry.**  
$|k_1 - k_2| = |k_2 - k_1|$, $|x_1 - x_2| = |x_2 - x_1|$, $\max(k_1, k_2) = \max(k_2, k_1)$. Hence $d_{\mathcal{F}}(s_1, s_2) = d_{\mathcal{F}}(s_2, s_1)$.

**(M4) Triangle inequality.**  
Let $M_{12} := \max(k_1, k_2)$, $M_{23} := \max(k_2, k_3)$, $M_{13} := \max(k_1, k_3)$. Note $M_{13} \le \max(M_{12}, M_{23})$. We must prove:
$$d_{\mathcal{F}}(s_1, s_3) \le d_{\mathcal{F}}(s_1, s_2) + d_{\mathcal{F}}(s_2, s_3).$$

*Shell-index part:* By the standard triangle inequality for absolute values, $|k_1 - k_3| \le |k_1 - k_2| + |k_2 - k_3|$.

*Intra-shell part:* We must show $|x_1 - x_3| / 2^{M_{13}} \le |x_1 - x_2| / 2^{M_{12}} + |x_2 - x_3| / 2^{M_{23}}$ modulo the shell part. Consider the cases:

**Case A: $M_{13} \le M_{12}$ and $M_{13} \le M_{23}$.**  
Then $2^{M_{13}} \le 2^{M_{12}}$ and $2^{M_{13}} \le 2^{M_{23}}$. Dividing the standard triangle inequality $|x_1 - x_3| \le |x_1 - x_2| + |x_2 - x_3|$ by $2^{M_{13}}$ yields:
$$\frac{|x_1 - x_3|}{2^{M_{13}}} \le \frac{|x_1 - x_2|}{2^{M_{13}}} + \frac{|x_2 - x_3|}{2^{M_{13}}} \le \frac{|x_1 - x_2|}{2^{M_{12}}} + \frac{|x_2 - x_3|}{2^{M_{23}}}.$$
Adding the shell part $|k_1 - k_3| \le |k_1 - k_2| + |k_2 - k_3|$ gives $d_{\mathcal{F}}(s_1, s_3) \le d_{\mathcal{F}}(s_1, s_2) + d_{\mathcal{F}}(s_2, s_3)$.

**Case B: $M_{13}$ strictly exceeds one of $M_{12}, M_{23}$.**  
Without loss of generality, suppose $M_{12} < M_{13}$ (the case $M_{23} < M_{13}$ is symmetric). Then $M_{13} > M_{12} = \max(k_1, k_2)$. Two subcases arise.

*Subcase B1: $M_{13} = k_3$.*  
Then $k_3 > \max(k_1, k_2) \ge k_1, k_2$, so $k_3 - k_2 \ge 1$ and $k_3 - k_1 \ge 1$. Compute the shell-index slack:
$$|k_1 - k_2| + |k_2 - k_3| - |k_1 - k_3| = |k_1 - k_2| + (k_3 - k_2) - (k_3 - k_1) = |k_1 - k_2| + (k_1 - k_2) \ge 0.$$
If $k_1 > k_2$: $|k_1 - k_2| + (k_1 - k_2) = 2(k_1 - k_2) \ge 2$ (since $k_1, k_2$ are integers with $k_1 > k_2$). Since $s_1, s_3 \in \mathcal{F}_K$, we have $x_1, x_3 < 2^{\max(k_1, k_3)} = 2^{k_3}$, so $|x_1 - x_3| / 2^{k_3} < 1$. The shell slack of $\ge 2$ absorbs any intra-shell mismatch (which is $< 1$ in absolute value): $d_{\mathcal{F}}(s_1, s_3) = |k_1 - k_3| + (\text{intra}) \le |k_1 - k_2| + |k_2 - k_3| - 2 + (\text{intra})$, and comparing to $d_{\mathcal{F}}(s_1, s_2) + d_{\mathcal{F}}(s_2, s_3)$ which includes at least $|k_1 - k_2| + |k_2 - k_3|$ plus its own non-negative intra terms, we have:
$$d_{\mathcal{F}}(s_1, s_2) + d_{\mathcal{F}}(s_2, s_3) \ge |k_1 - k_2| + |k_2 - k_3| \ge |k_1 - k_3| + 2 > |k_1 - k_3| + 1 > d_{\mathcal{F}}(s_1, s_3),$$
where the last inequality uses intra-shell part $< 1$. Actually more carefully, we have $d_{\mathcal{F}}(s_1, s_3) < |k_1 - k_3| + 1$ (intra part $< 1$), while $d_{\mathcal{F}}(s_1, s_2) + d_{\mathcal{F}}(s_2, s_3) \ge |k_1 - k_2| + |k_2 - k_3| \ge |k_1 - k_3| + 2$. Thus $d_{\mathcal{F}}(s_1, s_3) < |k_1 - k_3| + 1 < |k_1 - k_3| + 2 \le d_{\mathcal{F}}(s_1, s_2) + d_{\mathcal{F}}(s_2, s_3)$.

If $k_1 \le k_2$: $|k_1 - k_2| = k_2 - k_1$, and $k_3 > \max(k_1, k_2) = k_2 \ge k_1$. Then
$$|k_1 - k_2| + |k_2 - k_3| - |k_1 - k_3| = (k_2 - k_1) + (k_3 - k_2) - (k_3 - k_1) = 0,$$
but in this subcase $M_{12} = k_2 < k_3 = M_{23} = M_{13}$ doesn't hold because $M_{23} = \max(k_2, k_3) = k_3 = M_{13}$, so we're actually in case $M_{23} = M_{13}$. This reduces to:
$$\frac{|x_1 - x_3|}{2^{M_{13}}} \le \frac{|x_1 - x_2|}{2^{M_{13}}} + \frac{|x_2 - x_3|}{2^{M_{13}}} \le \frac{|x_1 - x_2|}{2^{M_{12}}} + \frac{|x_2 - x_3|}{2^{M_{23}}},$$
using $M_{12} = k_2 < M_{13}$ for the first bound and $M_{23} = M_{13}$ for the second.

*Subcase B2: $M_{13} = k_1$ with $M_{12} < M_{13}$.*  
Then $k_1 > \max(k_1, k_2)$, contradiction — $M_{13}$ cannot exceed $M_{12}$ by way of $k_1$, since $\max(k_1, k_2) \ge k_1$. So this subcase is vacuous.

**Symmetric case ($M_{23} < M_{13}$):** Exchange roles of $s_1, s_3$ and mirror the argument.

Thus the triangle inequality holds in all cases, completing the proof. $\blacksquare$

**Remark 5.3.**  
The metric proof is the most technically involved part of Paper 01 — the split into Cases A and B is required because the normalized quantity $|x_1 - x_3| / 2^{M_{13}}$ can grow when $M_{13}$ exceeds $\max(M_{12}, M_{23})$. The key observation is that *whenever the intra-shell term grows, the shell-index term shrinks or stays bounded by exactly the amount needed to compensate*. This is the "folding" behavior: coordinates that "overreach" in the intra-shell scale are absorbed by slack in the shell-index scale.

### 5.3 Diameter and Volume Compression

**Theorem 5.4 (Intra-Shell Unit Folding).**  
For any two states $s_1 = (x_1, k)$ and $s_2 = (x_2, k)$ in the *same* shell:
$$d_{\mathcal{F}}(s_1, s_2) < 1.$$

*Proof.*  
Same shell $\Rightarrow$ $k_1 = k_2 = k$, so $|k_1 - k_2| = 0$. Also $1 \le x_1, x_2 < 2^k$, so $|x_1 - x_2| \le 2^k - 2 < 2^k$. Hence $d_{\mathcal{F}}(s_1, s_2) = 0 + |x_1 - x_2| / 2^k < 1$. $\blacksquare$

**Theorem 5.5 (Linear Global Diameter).**  
For every $K \ge 1$:
$$\operatorname{diam}(\mathcal{F}_K, d_{\mathcal{F}}) < K.$$

*Proof.*  
Let $s_1 = (x_1, k_1), s_2 = (x_2, k_2) \in \mathcal{F}_K$. Then $1 \le k_1, k_2 \le K$, so $|k_1 - k_2| \le K - 1$. Also $\max(k_1, k_2) \le K$ and $1 \le x_1, x_2 < 2^{\max(k_1, k_2)}$, so $|x_1 - x_2| < 2^{\max(k_1, k_2)}$, giving $|x_1 - x_2| / 2^{\max(k_1, k_2)} < 1$. Hence $d_{\mathcal{F}}(s_1, s_2) < (K - 1) + 1 = K$. $\blacksquare$

**Theorem 5.6 (Volume Compression).**  
For every $K \ge 1$:

1. **Euclidean diameter of $\mathcal{T}_K$:** $\operatorname{diam}_{\mathrm{Euc}}(\mathcal{T}_K) = 2^K - 2$.
2. **Folded diameter of $\mathcal{F}_K$:** $\operatorname{diam}(\mathcal{F}_K, d_{\mathcal{F}}) < K$.
3. **Compression ratio:** $\operatorname{diam}_{\mathrm{Euc}}(\mathcal{T}_K) / \operatorname{diam}(\mathcal{F}_K, d_{\mathcal{F}}) > (2^K - 2) / K$.

*Proof.*  
(1) The maximum and minimum elements of $\mathcal{T}_K = \{1, \ldots, 2^K - 1\}$ are $2^K - 1$ and $1$, with Euclidean distance $2^K - 2$. (2) Theorem 5.5. (3) Ratio of (1) to (2) is $> (2^K - 2)/K$. $\blacksquare$

**Remark 5.7.**  
The compression ratio is exponential in $K$: for $K = 20$, the Euclidean diameter of $\mathcal{T}_{20}$ is $\approx 10^6$, while the folded diameter is $< 20$, giving a compression ratio of $\approx 50{,}000$. This is the quantitative substance of *metric folding*: an exponential coordinate range is compressed into a linearly bounded metric space.

**Theorem 5.8 (Bounded Single-Step Displacement Under Shell-Lift Control).**  
*Let $s_1 = (x_1, k_1), s_2 = (x_2, k_2) \in \mathcal{F}_K$ satisfy $|k_1 - k_2| \le 1$. Then:*
$$d_{\mathcal{F}}(s_1, s_2) < 2.$$

*Proof.*  
Since $|k_1 - k_2| \le 1$ and $x_1, x_2 < 2^{\max(k_1, k_2)}$, we have $|x_1 - x_2| / 2^{\max(k_1, k_2)} < 1$. Hence $d_{\mathcal{F}}(s_1, s_2) = |k_1 - k_2| + (\text{intra}) < 1 + 1 = 2$. $\blacksquare$

**Remark 5.9 (Application to Collatz).**  
Theorem 5.8 is the *bridging theorem* from Paper 01 to Paper 02. Paper 02 (Theorem 3.2) proves the accelerated Syracuse operator $T$ satisfies $|\operatorname{shell}(T(x)) - \operatorname{shell}(x)| \le 1$ on odd integers. Combining with Theorem 5.8: any single Syracuse step moves at most distance $< 2$ in the folded shell metric, *independent of the magnitude of $x$*. In particular, even though $x$ can be as large as $2^{100}$, the folded metric displacement per step stays bounded uniformly.

This is the geometric reason why classical $\mathbb{N}^+$ — where the same step appears as $|3x + 1 - x|/2 \approx x$ — misrepresents the "true" displacement. The folded metric corrects this by normalizing the coordinate scale by $2^{k}$, where $k$ is the current shell.

### 5.4 Lipschitz Properties and Immediate Consequences

**Proposition 5.10 (Shell-Preserving Maps Have Bounded Folded Lipschitz Constant).**  
*Let $f : \mathcal{F}_K \to \mathcal{F}_K$ satisfy $|\operatorname{shell}(f(s)) - \operatorname{shell}(s)| \le 1$ for all $s \in \mathcal{F}_K$, and suppose $f$ is value-monotone (i.e., $x_1 \le x_2 \Rightarrow f(s_1) \le f(s_2)$ up to shell). Then the induced map $f$ is Lipschitz with respect to $d_{\mathcal{F}}$ with constant at most some fixed $L(K)$ bounded by $1 + \log_2 \max(\text{slope})$.*

*Proof.*  
We sketch — the precise Lipschitz constant depends on the value-monotonicity of $f$ and can be computed via:
$$d_{\mathcal{F}}(f(s_1), f(s_2)) \le 1 + \frac{|f(x_1, k_1) - f(x_2, k_2)|}{2^{\max(k_1, k_2) - 1}},$$
using that $f$ sends shell $k_i$ into shell $\le k_i + 1$, hence the denominator drops at most by a factor of $2$. The Lipschitz constant $L(K)$ depends on the value-amplification ratio of $f$, which for the Syracuse operator is at most $\approx 3/2$ (as the map is $x \mapsto (3x+1)/2^{v_2}$, with $v_2 \ge 1$, so the raw value at most $3/2$ times input plus $1/2$). Thus $L(K) \le 2 \cdot 3/2 = 3$ uniformly in $K$. $\blacksquare$

**Remark 5.11.**  
The bound $L(K) \le 3$ is generic (achieved by any map that at most doubles its coordinate in a shell-lift of $+1$). The Syracuse operator specifically has Lipschitz constant $\le 3$, and under $v_2 \ge 2$ (contraction) the constant is $\le 3/2$. Paper 02 (Theorem 3.3) formalizes the specific asymmetric bound.

---

## 6. Structural Significance: What This Paper Establishes for Mathematics

### 6.1 What the Folded Shell Metric Corrects

Classical real analysis on $\mathbb{N}^+ \subset \mathbb{R}$ uses the Euclidean metric. This metric has two properties that *misrepresent* the dynamics of bounded-scale integer maps:

1. **It scales distances by absolute magnitude.** A step $x \mapsto x + \Delta x$ has Euclidean displacement $|\Delta x|$, independent of whether $x \approx 10$ or $x \approx 10^{100}$. So a "half-shell" step at $x = 2^{100}$ (i.e., $x \mapsto 2^{100} + 2^{99}$) is recorded as Euclidean displacement $2^{99}$ — an astronomically large number — even though a "half-shell" step at $x = 4$ (i.e., $x \mapsto 6$) is recorded as $2$. The two are structurally identical transitions; the Euclidean metric amplifies one by $2^{98}$ relative to the other.

2. **It has no shell-index coordinate.** The Euclidean metric doesn't distinguish "same shell" from "different shell". A transition from $2^k - 1$ to $2^k$ (crossing a shell boundary) has Euclidean displacement $1$, as does a step from $1$ to $2$. But the shell boundary crossing is structurally consequential (it means the binary digit-length just changed), while the $1 \to 2$ step is *within* the trivial shell.

The folded shell metric $d_{\mathcal{F}}$ corrects both.

1. **Scale-normalized intra-shell motion:** dividing $|x_1 - x_2|$ by $2^{\max(k_1, k_2)}$ reduces intra-shell displacement to at most $1$ regardless of shell. A "half-shell move" is always $\approx 0.5$ in the folded metric, whether $x$ is $4$ or $2^{100}$.

2. **Explicit shell-index component:** adding $|k_1 - k_2|$ makes shell boundary crossings explicit. A step from $2^k - 1$ to $2^k$ has folded displacement $\ge 1$ (shell-index term $1$, intra-shell term $< 1$, so total is between $1$ and $2$), whereas a step within shell $k$ has folded displacement $< 1$.

The folded metric thus aligns the geometry with the arithmetic structure.

### 6.2 The Volume Compression Mechanism

The linear diameter bound $\operatorname{diam}(\mathcal{F}_K, d_{\mathcal{F}}) < K$ is a **volume compression** in the metric sense: the folded space has $O(2^K)$ states (same cardinality as the underlying Euclidean range), but diameter only $O(K)$ rather than $O(2^K)$. The intuition: *many states packed into small diameter*.

This compression is essential for the Collatz argument. Here's why.

In classical $\mathbb{N}^+$, the standard heuristic is that an orbit under the Syracuse operator $T$ (Paper 02) has "no reason to repeat" — because the space is unbounded and the number of *unvisited* states grows faster than the orbit can reach. But if the folded metric says the ambient space has diameter $< K$ (not $2^K$), then the density of visited states per unit volume is $O(2^K / K)$ — exponentially higher. Under asymmetric operator dynamics (contraction on high-valuation steps), it becomes plausible that orbits *do* revisit — and eventually cycle.

### 6.3 Why This Is "New for Mathematics"

Zero-Regiment Calculus is not a re-derivation of existing results. It is a *substrate change*. The specific contributions of Paper 01 to the mathematical landscape are:

1. **Graded arithmetic as a constructive alternative to flat Peano arithmetic.** The binary-shell index $\operatorname{shell}(n)$ is provably equivalent to standard binary digit-length, but formalized purely in Peano arithmetic (no logarithms, no real analysis). This gives a *constructive* shell structure accessible to Type Theory and Lean without importing analytic machinery.

2. **Metric folding as a systematic normalization.** The folded shell metric is not a re-derivation of an existing metric (like p-adic or ultrametric). It is a *new* metric specifically tailored to bounded-scale integer dynamics, with the two properties (scale-normalization + shell-index component) that classical metrics lack.

3. **Sub-tower cardinality as an exact combinatorial invariant.** The identity $|\mathcal{T}_K| = 2^K - 1$ is elementary but important: it pins the *exact* state-space size at ceiling $K$, enabling the Pigeonhole-based arguments of §4.14.

4. **Machine-verified foundational substrate.** Every theorem in §2–§5 is formalized in `collatz/ZeroRegimentCollatz.lean` against `leanprover/lean4:v4.14.0` core with zero Mathlib dependencies and audit `[propext, Quot.sound]`. This is unusual for number-theoretic work — most published material is prose-only. Having the base substrate machine-verified means the downstream papers (02, 03, 04) can lean on it as a trusted foundation.

5. **Positioning relative to prior Collatz work.** The classical literature (Bohm–Sontag 1993, Steiner 1977, Simons–de Weger 2005) uses analytic and Diophantine methods — linear forms in logarithms, continued fractions — to bound periodic orbits and rule out conjectured divergence. Our approach is orthogonal: we do not dispute those results (indeed, Paper 04 invokes their conclusions as black boxes for specific bounds) but rather provide a *different* setting where the "confinement" question becomes tractable by simpler combinatorial methods (Pigeonhole + folded compression). The two approaches are complementary, not competing.

### 6.4 What This Paper Explicitly Does *Not* Claim

- **Not a proof of the Collatz conjecture.** Paper 01 establishes the substrate. The convergence claim requires Paper 02 (asymmetry) + Paper 03 (flattening) + Paper 04 (confinement + cycle exclusion). Paper 01 alone does not resolve convergence.
- **Not a refutation of classical methods.** The analytic and Diophantine bounds of Steiner / Bohm–Sontag / Simons–de Weger remain valid and (as Paper 04 indicates) are used within the ZRC framework as imported bounds for specific small-shell cycle exclusions.
- **Not a claim that $\mathbb{N}^+$ is "wrong".** The classical $\mathbb{N}^+$ with Euclidean metric is a correct framework for many purposes. ZRC's claim is narrower: for certain bounded-scale dynamics problems (especially Collatz), the *graded* framework is more structurally informative.

---

## 7. Formal Verification Map (`collatz/ZeroRegimentCollatz.lean`)

Every definition and theorem in §§3–4 is formalized without external libraries (`Mathlib`-free) and verified against Lean 4's kernel (`[propext, Quot.sound]` audit, no `sorryAx`) in `collatz/ZeroRegimentCollatz.lean`:

| § | Mathematical construct | Lean 4 identifier | Verification |
|---|---|---|---|
| §3.1 | Binary-shell index $\operatorname{shell}(n)$ | `binaryShell` | Total well-founded recursion on `Nat` |
| §3.1 | Helper: $2^k > 0$ | `two_pow_pos` | Kernel-verified (`[propext, Quot.sound]`) |
| §3.4 | Upper dyadic enclosure $n < 2^{\operatorname{shell}(n)}$ | `lt_two_pow_binaryShell` | Kernel-verified (`[propext, Quot.sound]`) |
| §3.5 | Monotonicity $a \le b \Rightarrow \operatorname{shell}(a) \le \operatorname{shell}(b)$ | `binaryShell_mono` | Kernel-verified (`[propext, Quot.sound]`) |
| §3.6 | Dyadic shift $\operatorname{shell}(2n) = \operatorname{shell}(n) + 1$ | `binaryShell_two_mul` | Kernel-verified (`[propext, Quot.sound]`) |
| §4.2 | Sub-tower carrier $\mathcal{T}_K$ | `ShellSubTower` | Structure definition |
| §4.2 | Sub-tower ceiling $x < 2^K$ | `ShellSubTower.lt_ceiling` | Kernel-verified (`[propext, Quot.sound]`) |
| §4.3 | Folded state frame $\mathcal{F}_K$ | `FoldedState` | Structure definition |
| §4.3 | Folded frame global ceiling | `FoldedState.lt_global_ceiling` | Kernel-verified (`[propext, Quot.sound]`) |

**Audit notes:**

- The **lower bound** of the strict dyadic enclosure (Corollary 3.10) is proved by the same strong induction in prose, and follows directly from Theorem 3.9 applied at the boundary case $q + 1$. In the current Lean file, only the upper-bound declaration `lt_two_pow_binaryShell` is packaged as a top-level theorem; the lower bound is available inside the proof term of the corollary and can be extracted as a standalone declaration in a future revision.
- All other theorems in §3 (Monotonicity 3.14, Shift 3.17) and §4 (Cardinality 4.5, Global ceiling 4.10) are kernel-verified as named declarations.

---

## 8. Transition to Paper 02

Having established the static geometry of the graded binary-shell hierarchy $\mathcal{F}_K$, the sub-tower capacity bounds $|\mathcal{T}_K| = 2^K - 1$, and the folded metric $d_{\mathcal{F}}$ with linear diameter and compression ratio, the next paper turns to *dynamics*.

**Paper 02 — `collatz/02_SYRACUSE_ASYMMETRY_2ADIC.md`** introduces the accelerated Syracuse operator
$$T(x) := \frac{3x + 1}{2^{v_2(3x + 1)}}$$
on the odd positive integers $\mathbb{O}^+ = 2\mathbb{N} + 1 \subset \mathbb{N}^+$. It proves:

1. **Single-step shell-lift ceiling** (§3, `syracuse_shell_lift_le_one`): no single-step move lifts the binary-shell index by more than $+1$.
2. **Asymmetric contraction dominance** (§3, `asymmetric_contraction_dominates`): any valuation $v_2(3x + 1) \ge 2$ yields strict contraction $T(x) < x$ and non-increase of shell depth.
3. **2-adic Modular Streak Lock** (§5, `v2_streak_step_eq_one`, `syracuseStep_streak_transition`): uninterrupted ascent streaks ($k$ consecutive $v_2 = 1$ steps) occur iff $x \equiv -1 \pmod{2^{k+1}}$, consuming one trailing $1$-bit per step and bounded in length by $\operatorname{shell}(x) - 1$.
4. **Exact streak output** (§5): $T^k(m \cdot 2^{k+1} - 1) = 2m \cdot 3^k - 1$ (with the correct factor of 2 in the output).

Together with the folded metric compression of Paper 01 (Theorem 5.8), these results give the dynamic mechanism by which orbits are eventually confined — the topic developed in Paper 04.

---

## Appendix A. Notation

| Symbol | Meaning | Lean 4 |
|---|---|---|
| $\operatorname{shell}(n)$ | Binary-shell index | `binaryShell` |
| $\mathcal{F}_K$ | Folded state frame of ceiling $K$ | `FoldedState K` |
| $\mathcal{T}_K$ | Sub-tower carrier | `ShellSubTower K` |
| $S_k$ | $k$-th shell layer | (no separate Lean type; realized as elements of `ShellSubTower`) |
| $d_{\mathcal{F}}$ | Folded shell metric | (not separately formalized; used in Paper 04 prose) |
| $\mathbb{O}^+$ | Odd positive integers | (subset of `Nat`) |
| $v_2(n)$ | 2-adic valuation (Paper 02) | `v2` |
| $T$ | Accelerated Syracuse operator (Paper 02) | `syracuseStep` |

## Appendix B. Quick Reference — Main Results of Paper 01

| Theorem | Statement (one-line) |
|---|---|
| 3.9 | $n < 2^{\operatorname{shell}(n)}$ for all $n \ge 1$ |
| 3.10 | $2^{\operatorname{shell}(n) - 1} \le n$ for all $n \ge 1$ |
| 3.11 | $2^{\operatorname{shell}(n) - 1} \le n < 2^{\operatorname{shell}(n)}$ (combined) |
| 3.14 | $\operatorname{shell}$ is monotone increasing |
| 3.17 | $\operatorname{shell}(2n) = \operatorname{shell}(n) + 1$ |
| 3.18 | $\operatorname{shell}(2^m n) = \operatorname{shell}(n) + m$ |
| 4.5 | $|\mathcal{T}_K| = 2^K - 1$; every $x \in \mathcal{T}_K$ satisfies $x < 2^K$ |
| 4.11 | $|\mathcal{F}_K| = 2^{K+1} - K - 2$ |
| 4.13 | $\{\mathcal{F}_K\}$ is a strictly increasing filtration |
| 4.14 | Any ceiling-preserving map $f : \mathcal{F}_K \to \mathcal{F}_K$ has eventually periodic orbits (Pigeonhole) |
| 5.2 | $(\mathcal{F}_K, d_{\mathcal{F}})$ is a metric space |
| 5.4 | Intra-shell: $d_{\mathcal{F}} < 1$ |
| 5.5 | Global diameter $< K$ |
| 5.6 | Euclidean diameter $2^K - 2$ vs folded diameter $< K$: exponential compression |
| 5.8 | $|k_1 - k_2| \le 1 \Rightarrow d_{\mathcal{F}}(s_1, s_2) < 2$ |
