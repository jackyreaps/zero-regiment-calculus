# The Flattening Projection Φ, Canonical Section σ, and Fiber Geometry
## Paper 03 — Two-Way Quotient & Lift Bridge of the `collatz/` Proof Stack

**Author:** James Dean (JackyReaps)  
**Repository:** [JackyReaps/zero-regiment-calculus](https://github.com/JackyReaps/zero-regiment-calculus)  
**Foundation:** [Zero-Regiment Calculus, DOI: 10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436)  
**Formal Companion:** `collatz/ZeroRegimentCollatz.lean` (Lean 4 `v4.14.0`, zero dependencies, axiom audit `[propext, Quot.sound]`)  
**MSC 2020:** 03F60 (Constructive analysis), 11B75 (Combinatorial number theory), 03B30 (Foundations of mathematics)

---

## Abstract

In Papers 01 and 02, we constructed the graded hierarchy of finite binary-shell frames $\{\mathcal{F}_K\}_{K \ge 1}$ equipped with the folded shell metric $d_{\mathcal{F}}$, and analyzed the accelerated Syracuse operator $T$ on its odd-integer layer. We proved the strict single-step shell ceiling ($\Delta k \le +1$), asymmetric contraction dominance ($v_2(3x + 1) \ge 2 \implies T(x) < x$), and 2-adic modular streak exhaustion ($x \equiv -1 \pmod{2^{k+1}}$) — all within the graded framework.

In this third paper, we resolve the structural relationship between the graded hierarchy $\{\mathcal{F}_K\}$ and classical Peano arithmetic $\mathbb{N}^+$ through a **two-way bridge**: the forward **flattening projection** $\Phi_K : \mathcal{F}_K \to \mathbb{N}^+$ and the backward **canonical section** $\sigma : \mathbb{N}^+ \to \bigsqcup_{K \ge 1} \mathcal{F}_K$. We prove:

1. **Isometric-embedding and direct-system structure** of $\{\mathcal{F}_K\}$ (§2): the frame inclusions $\iota_{K_1, K_2}$ are isometric for the folded shell metric, forming a directed system.

2. **Naturality and capacity erasure** of $\Phi$ (§3): the flattening maps commute with the frame inclusions, and the map $\Phi$ erases both shell index $k$ and ambient ceiling $K$ — so distinct graded states with equal substrate value project to identical integers.

3. **Canonical section and round-trip identity** (§4, §5): every positive integer lifts canonically to its minimal enclosing frame $\mathcal{F}_{\mathrm{shell}(n)}$ via $\sigma(n) = (n, \mathrm{shell}(n))$, with $\Phi(\sigma(n)) = n$ verified by `rfl` in Lean.

Every formal claim is cross-referenced to `collatz/ZeroRegimentCollatz.lean`; a verification map (§8) distinguishes kernel-verified declarations from prose arguments.

---

## 1. Introduction: The Coordinate-Artifact Thesis

### 1.1 The Tension Between Graded and Flat Frameworks

Zero-Regiment Calculus (ZRC) in its foundational form ([DOI: 10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436)) takes graded, capacity-bounded shells as primitive. In the Collatz sector (Papers 01–02), the relevant shells are the binary-shell frames $\mathcal{F}_K$ of capacity $K$, equipped with the folded shell metric $d_{\mathcal{F}}$ that compresses exponential Euclidean volume into a linearly bounded metric space.

Classical Collatz analysis, by contrast, takes flat Peano arithmetic $\mathbb{N}^+$ with the Euclidean metric as primitive. Two distinct mathematical objects therefore appear to be "the same integers" — the graded values $(x, k) \in \mathcal{F}_K$ and the flat integers $x \in \mathbb{N}^+$. This paper formalizes the exact relationship between them.

### 1.2 The Central Claim

We show that $\mathbb{N}^+$ is realized as a *non-injective forgetful quotient* of the graded hierarchy:
$$\mathbb{N}^+ \cong \Bigl(\bigsqcup_{K \ge 1} \mathcal{F}_K\Bigr) \Big/ {\sim}$$
where the equivalence relation $(K_1, (x_1, k_1)) \sim (K_2, (x_2, k_2)) \iff x_1 = x_2$ forgets the shell index and the ambient ceiling.

**Consequences.** Once this identification is established:

1. **Classical arithmetic is a projection, not a foundation.** Peano arithmetic's integers are shadows of graded folded states; the shell depth $k$ and ceiling $K$ were present but discarded at projection time.

2. **Apparent divergences are coordinate artifacts.** In classical $\mathbb{N}^+$, an orbit under the Syracuse operator can appear to "drift unboundedly" because the flat framework cannot see the ceiling. In the graded framework, the folded metric of Paper 01 (Theorem 5.8) bounds single-step displacement by $< 2$, and Paper 02's streak exhaustion bound limits ascents — confining orbits to finite frames.

3. **The bridge is two-way.** Forward, the flattening projection $\Phi_K$ forgets metadata. Backward, the canonical section $\sigma$ reconstructs the *minimal* enclosing frame from the value alone (since $\mathrm{shell}(n)$ is a deterministic function of $n$). This asymmetry — projection is many-to-one, section is one-to-one — is what makes flat arithmetic "usable" and ZRC "informative."

### 1.3 Organization

§2 develops the category of graded frames. §3 defines the flattening projection and proves its naturality and capacity erasure. §4 establishes the quotient isomorphism $\mathbb{N}^+ \cong \widetilde{\mathcal{F}} / {\sim}$. §5 defines the canonical section and proves the round-trip identity. §6 analyzes fiber geometry and the exposure of classical Collatz phenomena. §7 discusses what this establishes for mathematics. §8 provides the Lean 4 verification map. §9 transitions to Paper 04.

---

## 2. Category of Graded Shell Frames

### 2.1 Recall from Paper 01

From Paper 01, Definition 4.8 and Theorem 4.10:

- The **folded state frame** of ceiling $K \ge 1$ is
  $$\mathcal{F}_K := \left\{ (x, k) \in \mathbb{N}^+ \times \mathbb{N}^+ \mid 1 \le k \le K \text{ and } x < 2^k \right\}.$$
- Every $(x, k) \in \mathcal{F}_K$ satisfies $x < 2^k \le 2^K$ (Theorem 4.10).
- The cardinality is $|\mathcal{F}_K| = 2^{K+1} - K - 2$ (Theorem 4.11).
- The frames form a strict filtration $\mathcal{F}_1 \subsetneq \mathcal{F}_2 \subsetneq \cdots$ (Proposition 4.13).

The **folded shell metric** (Paper 01, Definition 5.1) on $\mathcal{F}_K$ is
$$d_{\mathcal{F}}\bigl((x_1, k_1), (x_2, k_2)\bigr) := |k_1 - k_2| + \frac{|x_1 - x_2|}{2^{\max(k_1, k_2)}}.$$

### 2.2 Frame Inclusions

**Definition 2.1 (Frame Inclusion $\iota_{K_1, K_2}$).**  
For integers $1 \le K_1 \le K_2$, define the **frame inclusion** $\iota_{K_1, K_2} : \mathcal{F}_{K_1} \to \mathcal{F}_{K_2}$ by:
$$\iota_{K_1, K_2}(x, k) := (x, k).$$

**Well-definedness.** If $(x, k) \in \mathcal{F}_{K_1}$ then $1 \le k \le K_1 \le K_2$ and $x < 2^k$, so $(x, k) \in \mathcal{F}_{K_2}$. The map is well-defined.

**Remark 2.2 (Not separately formalized in Lean).**  
The inclusion $\iota_{K_1, K_2}$ is not a separate Lean declaration; `FoldedState K` is a parameterized type, and `FoldedState K_1` and `FoldedState K_2` are distinct types whose elements can be compared *after* forgetting the ceiling. The Lean declaration `flatten : {K : Nat} → FoldedState K → Nat` handles the projection across all $K$ uniformly. Where the paper writes $\iota_{K_1, K_2}$, it is describing a paper-level morphism in the categorical sense.

### 2.3 Isometric-Embedding Theorem

**Theorem 2.3 (Isometric Embedding — Paper-Level Claim).**  
For all integers $1 \le K_1 \le K_2$, the frame inclusion $\iota_{K_1, K_2}$ is an **isometric embedding** of $(\mathcal{F}_{K_1}, d_{\mathcal{F}})$ into $(\mathcal{F}_{K_2}, d_{\mathcal{F}})$:
$$d_{\mathcal{F}}\bigl(\iota_{K_1, K_2}(s_1), \iota_{K_1, K_2}(s_2)\bigr) = d_{\mathcal{F}}(s_1, s_2) \qquad \text{for all } s_1, s_2 \in \mathcal{F}_{K_1}.$$

*Proof.*  
By Paper 01, Definition 5.1, the folded shell distance
$$d_{\mathcal{F}}\bigl((x_1, k_1), (x_2, k_2)\bigr) = |k_1 - k_2| + \frac{|x_1 - x_2|}{2^{\max(k_1, k_2)}}$$
depends only on the coordinates $(x_i, k_i)$, not on the ambient ceiling $K$. Since $\iota_{K_1, K_2}$ preserves both coordinates identically, $d_{\mathcal{F}}$ is preserved. ∎

### 2.4 Direct-System Axioms

**Proposition 2.4 (Directed System Structure — Paper-Level Claim).**  
The family $(\{\mathcal{F}_K\}_{K \ge 1}, \{\iota_{K_1, K_2}\}_{1 \le K_1 \le K_2})$ satisfies:
1. **Identity:** $\iota_{K, K} = \mathrm{id}_{\mathcal{F}_K}$ for every $K \ge 1$.
2. **Composition:** $\iota_{K_2, K_3} \circ \iota_{K_1, K_2} = \iota_{K_1, K_3}$ for all $1 \le K_1 \le K_2 \le K_3$.
3. **Directedness:** for any $K_1, K_2 \ge 1$, the integer $K_3 := \max(K_1, K_2)$ satisfies $K_3 \ge K_1, K_2$.

*Proof.*  
(1) $\iota_{K, K}(x, k) = (x, k)$. (2) Both sides evaluate to $(x, k)$ at the coordinate level. (3) Trivially. ∎

**Definition 2.5 (Total Space $\widetilde{\mathcal{F}}$).**  
Define the **total space of graded folded states** as the disjoint union
$$\widetilde{\mathcal{F}} := \bigsqcup_{K = 1}^{\infty} \mathcal{F}_K = \left\{ (K, x, k) \in \mathbb{N}^+ \times \mathbb{N}^+ \times \mathbb{N}^+ \mid 1 \le k \le K \text{ and } x < 2^k \right\}.$$

**Remark 2.6.**  
Elements of $\widetilde{\mathcal{F}}$ carry three coordinates: the ambient ceiling $K$, the substrate value $x$, and the local shell depth $k$. The additional $K$-coordinate distinguishes "the same value at different ceilings" as distinct elements of the total space, even though their $(x, k)$-projections agree. This is essential for stating the non-injectivity of the flattening map (§3) rigorously.

---

## 3. The Flattening Projection

### 3.1 Definition

**Definition 3.1 (Flattening Projection $\Phi_K$ — Lean: `flatten`).**  
For each ceiling $K \ge 1$, define the **flattening projection** $\Phi_K : \mathcal{F}_K \to \mathbb{N}^+$ by forgetting the shell depth $k$:
$$\Phi_K(x, k) := x.$$

In Lean (`collatz/ZeroRegimentCollatz.lean`):

```lean
def flatten {K : Nat} (s : FoldedState K) : Nat :=
  s.val
```

**Remark 3.2 (Lean's universe-polymorphic version).**  
The Lean declaration is polymorphic in $K$: `flatten : {K : Nat} → FoldedState K → Nat`. It is a single function that, for any $K$, extracts the `val` field. Writing $\Phi_K$ in prose is a shorthand for "the restriction of `flatten` to type `FoldedState K`."

### 3.2 Naturality

**Proposition 3.3 (Flattening Naturality — Paper-Level Claim).**  
For all $1 \le K_1 \le K_2$:
$$\Phi_{K_2} \circ \iota_{K_1, K_2} = \Phi_{K_1}.$$

*Proof.*  
For any $(x, k) \in \mathcal{F}_{K_1}$:
$$\Phi_{K_2}\bigl(\iota_{K_1, K_2}(x, k)\bigr) = \Phi_{K_2}(x, k) = x = \Phi_{K_1}(x, k). ∎$$

### 3.3 Surjectivity

**Theorem 3.4 (Surjectivity of $\Phi_K$ — Paper-Level Claim).**  
For every $n \in \mathbb{N}^+$ and every ceiling $K \ge \mathrm{shell}(n)$, there exists a state $s = (x, k) \in \mathcal{F}_K$ with $\Phi_K(s) = n$.

*Proof.*  
Let $x := n$ and $k := \mathrm{shell}(n)$. By Paper 01, Theorem 3.9, $n < 2^{\mathrm{shell}(n)} = 2^k$. By hypothesis $K \ge \mathrm{shell}(n) = k$, so $1 \le k \le K$. Hence $(n, k) \in \mathcal{F}_K$ by Definition 4.8 of Paper 01. Then $\Phi_K(n, k) = n$. ∎

**Corollary 3.5 (Surjectivity at Minimal Ceiling).**  
For every $n \in \mathbb{N}^+$, there exists $(x, k) \in \mathcal{F}_{\mathrm{shell}(n)}$ with $\Phi(x, k) = n$ — namely $(x, k) = (n, \mathrm{shell}(n))$.

*Proof.*  
Take $K = \mathrm{shell}(n)$ in Theorem 3.4. ∎

### 3.4 Capacity Erasure (Non-Injectivity)

**Theorem 3.6 (Capacity Erasure — Lean: `flatten_erases_capacity`).**  
Let $K_1, K_2 \ge 1$ be integers, and let $s_1 \in \mathcal{F}_{K_1}$, $s_2 \in \mathcal{F}_{K_2}$ with $s_1 = (x_1, k_1)$ and $s_2 = (x_2, k_2)$. If $x_1 = x_2$, then:
$$\Phi_{K_1}(s_1) = \Phi_{K_2}(s_2).$$

*Proof.*  
By Definition 3.1, $\Phi_{K_1}(s_1) = x_1$ and $\Phi_{K_2}(s_2) = x_2$. By hypothesis $x_1 = x_2$, so the projections agree.

The Lean declaration `flatten_erases_capacity`:

```lean
theorem flatten_erases_capacity {K₁ K₂ : Nat}
    (s₁ : FoldedState K₁) (s₂ : FoldedState K₂)
    (hval : s₁.val = s₂.val) :
    flatten s₁ = flatten s₂ :=
  hval
```

The proof term is `hval` — the input hypothesis that the values are equal. Since `flatten s = s.val` by definition, `flatten s₁ = s₁.val = s₂.val = flatten s₂`. ∎

**Remark 3.7 (What the Lean theorem proves — and what it does not).**  
The proof of `flatten_erases_capacity` is `hval`: the hypothesis that the values are equal is precisely the conclusion. The theorem is *trivially true* by definition — `flatten` ignores `K` and `k`, retaining only `val`.

What this triviality establishes, in context, is: **the flattening projection loses $K$- and $k$-information**. The substantive corollary is:

**Corollary 3.8 (Non-Injectivity on $\widetilde{\mathcal{F}}$ — Paper-Level Claim).**  
The extension $\widetilde{\Phi} : \widetilde{\mathcal{F}} \to \mathbb{N}^+$ defined by $\widetilde{\Phi}(K, x, k) := x$ is **non-injective**.

*Proof.*  
Consider the two elements $(1, 1, 1)$ and $(2, 1, 1)$ of $\widetilde{\mathcal{F}}$. Both are well-defined by Definition 2.5:
- $(1, 1, 1)$: $K = 1$, $k = 1 \le 1$, $x = 1 < 2^1 = 2$. ✓
- $(2, 1, 1)$: $K = 2$, $k = 1 \le 2$, $x = 1 < 2^1 = 2$. ✓

They are distinct elements of $\widetilde{\mathcal{F}}$ (different $K$ components). Yet
$$\widetilde{\Phi}(1, 1, 1) = 1 = \widetilde{\Phi}(2, 1, 1).$$
Thus $\widetilde{\Phi}$ is non-injective. ∎

**Remark 3.9 (Structural reading).**  
The elements $(1, 1, 1)$ and $(2, 1, 1)$ differ *only* in the ceiling $K$: they have the same substrate value $x = 1$ and the same shell depth $k = 1$. The ceiling $K$ parameterizes "how much headroom" the state has before the frame boundary — $(1, 1, 1)$ has zero headroom (at the ceiling), whereas $(2, 1, 1)$ has headroom of $1$. The flattening projection discards this headroom information: a state with residual waist $W_K(x, k) := K - k$ is indistinguishable from a state with $W_K(x, k) = 0$.

---

## 4. The Degenerate Direct Limit and Quotient Isomorphism

### 4.1 The Total-Space Flattening Map

**Definition 4.1 (Total Flattening Map $\widetilde{\Phi}$).**  
Define $\widetilde{\Phi} : \widetilde{\mathcal{F}} \to \mathbb{N}^+$ by:
$$\widetilde{\Phi}(K, x, k) := x.$$

**Remark 4.2 (Consistency with $\Phi_K$).**  
For every $K \ge 1$ and every $s = (x, k) \in \mathcal{F}_K$:
$$\widetilde{\Phi}(K, x, k) = x = \Phi_K(x, k).$$
So $\widetilde{\Phi}$ restricts to $\Phi_K$ on each fiber-over-$K$ slice.

### 4.2 Quotient Isomorphism

**Theorem 4.3 (Quotient Structure of $\mathbb{N}^+$ — Paper-Level Claim).**  
Let $\sim$ be the equivalence relation on $\widetilde{\mathcal{F}}$ defined by
$$(K_1, x_1, k_1) \sim (K_2, x_2, k_2) \iff x_1 = x_2.$$
Then the induced map $\bar{\Phi} : \widetilde{\mathcal{F}} / {\sim} \to \mathbb{N}^+$ defined by $\bar{\Phi}([(K, x, k)]) := x$ is a bijection.

*Proof.*  
- **Well-definedness:** if $(K_1, x_1, k_1) \sim (K_2, x_2, k_2)$ then $x_1 = x_2$, so $\bar{\Phi}$ assigns the same value to both representatives. ✓
- **Surjectivity:** for any $n \in \mathbb{N}^+$, the element $(K, n, \mathrm{shell}(n))$ with $K = \mathrm{shell}(n)$ is in $\widetilde{\mathcal{F}}$ by Theorem 3.4. Then $\bar{\Phi}([(K, n, \mathrm{shell}(n))]) = n$. ✓
- **Injectivity:** if $\bar{\Phi}([(K_1, x_1, k_1)]) = \bar{\Phi}([(K_2, x_2, k_2)])$, then $x_1 = x_2$, so $(K_1, x_1, k_1) \sim (K_2, x_2, k_2)$, so the equivalence classes are equal. ✓ ∎

### 4.3 What the Quotient Erases

**Proposition 4.4 (Structural Invariants Lost Under $\widetilde{\Phi}$ — Paper-Level Claim).**  
Passing from $\widetilde{\mathcal{F}}$ to $\mathbb{N}^+ \cong \widetilde{\mathcal{F}} / {\sim}$ destroys four categories of structural data:

1. **Ambient ceiling $K$:** the parameter controlling the maximal shell depth reachable before frame saturation.

2. **Local shell depth $k$:** the position within the current shell layer.

3. **Residual waist $W_K(x, k) := K - k$:** the "headroom" available before hitting the frame boundary. Since $W_K$ depends on both $K$ and $k$, it is erased by the projection.

4. **Folded-metric distances:** the metric $d_{\mathcal{F}}$ on $\mathcal{F}_K$ (Paper 01, Theorem 5.2) is defined using shell-depth differences $|k_1 - k_2|$ and normalized coordinate differences $|x_1 - x_2|/2^{\max(k_1, k_2)}$. Under $\widetilde{\Phi}$, the shell-depth term vanishes (all $k$ collapse), and the coordinate term is unnormalized — turning a scale-invariant metric into the Euclidean metric $|x_1 - x_2|$.

*Proof.*  
Each item is a direct consequence of the definition of $\widetilde{\Phi}$: the projection retains only the $x$-coordinate, so any function of $(K, k)$ alone or of $(K, x, k)$ not determined by $x$ alone cannot be recovered from $\widetilde{\Phi}(K, x, k)$.

For item (4), in $\mathcal{F}_K$ two states $(x_1, k_1)$ and $(x_2, k_2)$ may have small $d_{\mathcal{F}}$-distance (e.g., $< 2$ if $|k_1 - k_2| \le 1$, Paper 01 Theorem 5.8) but large Euclidean distance $|x_1 - x_2|$. The flattening map forgets the shell coordinate and computes only $|x_1 - x_2|$ — exponentially larger when $x$ is large. ∎

---

## 5. The Canonical Section

### 5.1 Definition and Well-Definedness

**Definition 5.1 (Canonical Section $\sigma$ — Lean: `canonicalLift`).**  
Define the **canonical section** $\sigma : \mathbb{N}^+ \to \widetilde{\mathcal{F}}$ by:
$$\sigma(n) := \bigl(\mathrm{shell}(n),\; n,\; \mathrm{shell}(n)\bigr).$$

In Lean (`collatz/ZeroRegimentCollatz.lean`):

```lean
def canonicalLift (n : Nat) (hn : 0 < n) : FoldedState (binaryShell n) where
  val := n
  shell := binaryShell n
  bound_shell := Nat.le_refl _
  in_frame := lt_two_pow_binaryShell n hn
```

**Well-definedness (paper-level).**  
For $n \in \mathbb{N}^+$:
- $\mathrm{shell}(n) \ge 1$ (since $\mathrm{shell}$ is monotone increasing with $\mathrm{shell}(1) = 1$, Paper 01 Theorem 3.14 + Lemma 3.6).
- $n < 2^{\mathrm{shell}(n)}$ (Paper 01, Theorem 3.9).
- Therefore $(n, \mathrm{shell}(n)) \in \mathcal{F}_{\mathrm{shell}(n)}$ by Definition 4.8 of Paper 01.
- Hence $\sigma(n) \in \widetilde{\mathcal{F}}$. ✓

**Lean's packaging.** In Lean, `canonicalLift n hn` returns a `FoldedState (binaryShell n)`, i.e., an element of the specific frame $\mathcal{F}_{\mathrm{shell}(n)}$. The paper's $\sigma(n)$ is recovered by pairing `canonicalLift n hn` with the ceiling tag $K = \mathrm{shell}(n)$ — at the $\Sigma K.\, \text{FoldedState } K$ level.

### 5.2 Minimal Ceiling Uniqueness

**Theorem 5.2 (Uniqueness of Minimal Ceiling — Paper-Level Claim).**  
Let $n \in \mathbb{N}^+$, and let $(K, x, k) \in \widetilde{\mathcal{F}}$ satisfy $x = n$ (i.e., $(K, x, k) \in \widetilde{\Phi}^{-1}(n)$). Then:
$$\mathrm{shell}(n) \le k \le K.$$
Equivalently, $\sigma(n) = (\mathrm{shell}(n), n, \mathrm{shell}(n))$ is the lexicographically minimal element of the fiber $\widetilde{\Phi}^{-1}(n)$ under the order $(K_1, k_1) \preceq (K_2, k_2) \iff K_1 \le K_2 \text{ and } k_1 \le k_2$.

*Proof.*  
Let $(K, x, k) \in \widetilde{\mathcal{F}}$ with $x = n$. By Definition 2.5: $1 \le k \le K$ and $n = x < 2^k$.

The smallest $k'$ with $n < 2^{k'}$ is exactly $\mathrm{shell}(n)$ — this is Paper 01, Corollary 3.12 (the uniqueness of the shell index characterized by the dyadic enclosure $2^{k'-1} \le n < 2^{k'}$). Suppose toward a contradiction $k < \mathrm{shell}(n)$. Then $k \le \mathrm{shell}(n) - 1$, so $2^k \le 2^{\mathrm{shell}(n) - 1} \le n$ (Paper 01, Corollary 3.10), contradicting $n < 2^k$. Hence $k \ge \mathrm{shell}(n)$, giving $\mathrm{shell}(n) \le k \le K$.

Therefore $\sigma(n)$ has $(K, k)$-coordinates $(\mathrm{shell}(n), \mathrm{shell}(n))$, which are $\preceq$ every other $(K, k)$-coordinates in the fiber. ∎

**Corollary 5.3 (Characterization of the Fiber — Paper-Level Claim).**  
For every $n \in \mathbb{N}^+$:
$$\widetilde{\Phi}^{-1}(n) = \left\{ (K, n, k) \in \widetilde{\mathcal{F}} \mid \mathrm{shell}(n) \le k \le K \right\}.$$

*Proof.*  
($\subseteq$) If $(K, x, k) \in \widetilde{\Phi}^{-1}(n)$, then $x = n$, and by Theorem 5.2, $\mathrm{shell}(n) \le k \le K$.  
($\supseteq$) If $(K, n, k)$ has $\mathrm{shell}(n) \le k \le K$, then $n < 2^{\mathrm{shell}(n)} \le 2^k$ (Paper 01, Theorem 3.9 + monotonicity), so $x = n < 2^k$, and $(K, n, k) \in \widetilde{\mathcal{F}}$ with $\widetilde{\Phi}(K, n, k) = n$. ✓ ∎

### 5.3 Round-Trip Identity

**Theorem 5.4 (Section-Projection Round Trip — Lean: `flatten_canonicalLift`).**  
For every $n \in \mathbb{N}^+$:
$$\Phi_{\mathrm{shell}(n)}\bigl(\sigma(n)\bigr) = n.$$

*Proof.*  
By Definition 5.1, $\sigma(n) = (\mathrm{shell}(n), n, \mathrm{shell}(n))$. Its projection is $\Phi_{\mathrm{shell}(n)}(n, \mathrm{shell}(n)) = n$ (Definition 3.1). ✓

The Lean declaration:

```lean
theorem flatten_canonicalLift (n : Nat) (hn : 0 < n) :
    flatten (canonicalLift n hn) = n :=
  rfl
```

**Remark 5.5.**  
The `rfl` proof is possible because both sides reduce definitionally: `flatten (canonicalLift n hn)` unfolds to `(canonicalLift n hn).val`, which unfolds to `n`. This is a **definitional equality**, not merely a provable equality — the strongest kind of Lean verification available.

**Corollary 5.6 (Right-Inverse Property).**  
The composite $\widetilde{\Phi} \circ \sigma : \mathbb{N}^+ \to \mathbb{N}^+$ equals the identity on $\mathbb{N}^+$.

*Proof.*  
For $n \in \mathbb{N}^+$, $\widetilde{\Phi}(\sigma(n)) = \widetilde{\Phi}(\mathrm{shell}(n), n, \mathrm{shell}(n)) = n$. ∎

**Remark 5.7 (Section Is Not a Retract).**  
The composite $\sigma \circ \widetilde{\Phi} : \widetilde{\mathcal{F}} \to \widetilde{\mathcal{F}}$ is *not* the identity on $\widetilde{\mathcal{F}}$: for $(K, x, k) \in \widetilde{\mathcal{F}}$ with $K > \mathrm{shell}(x)$ or $k > \mathrm{shell}(x)$,
$$\sigma(\widetilde{\Phi}(K, x, k)) = \sigma(x) = (\mathrm{shell}(x), x, \mathrm{shell}(x)) \ne (K, x, k).$$
Thus $\sigma$ is a section (right-inverse of $\widetilde{\Phi}$) but not a retract (left-inverse). This asymmetry — $\widetilde{\Phi} \circ \sigma = \mathrm{id}$ but $\sigma \circ \widetilde{\Phi} \ne \mathrm{id}$ — is the categorical essence of "flattening is many-to-one."
---

## 6. Fiber Geometry and Exposure of Classical Phenomena

### 6.1 Fiber Cardinality

**Theorem 6.1 (Fiber Cardinality — Paper-Level Claim).**  
For every $n \in \mathbb{N}^+$, the fiber $\widetilde{\Phi}^{-1}(n)$ is countably infinite. More explicitly, for each ceiling $K \ge \mathrm{shell}(n)$, the fiber contains exactly $K - \mathrm{shell}(n) + 1$ elements with ambient ceiling $K$:
$$\#\bigl(\widetilde{\Phi}^{-1}(n) \cap (\{K\} \times \mathcal{F}_K)\bigr) = K - \mathrm{shell}(n) + 1.$$

*Proof.*  
By Corollary 5.3, $\widetilde{\Phi}^{-1}(n) = \{(K, n, k) \mid \mathrm{shell}(n) \le k \le K\}$. Fixing $K \ge \mathrm{shell}(n)$, the allowable $k$-values are $\mathrm{shell}(n), \mathrm{shell}(n) + 1, \ldots, K$ — total $K - \mathrm{shell}(n) + 1$ choices. Summing over all $K \ge \mathrm{shell}(n)$:
$$\sum_{K = \mathrm{shell}(n)}^{\infty} \bigl(K - \mathrm{shell}(n) + 1\bigr) = \sum_{j = 1}^{\infty} j = \infty.$$
Thus the fiber is countably infinite. ∎

**Corollary 6.2 (Minimal Fiber Element).**  
The unique lexicographically minimal element of the fiber $\widetilde{\Phi}^{-1}(n)$ is $\sigma(n) = (\mathrm{shell}(n), n, \mathrm{shell}(n))$.

*Proof.*  
By Theorem 5.2, $(\mathrm{shell}(n), \mathrm{shell}(n))$ is the minimal $(K, k)$ pair. Any other element has $K > \mathrm{shell}(n)$ or $k > \mathrm{shell}(n)$. ∎

### 6.2 Worked Example: The Fiber at $n = 27$

Let $n = 27$. By Paper 01, Theorem 3.11 (dyadic enclosure):
- $2^4 = 16 \le 27 < 32 = 2^5$, so $\mathrm{shell}(27) = 5$.
- Minimal fiber element: $\sigma(27) = (5, 27, 5)$.
- Other fiber elements, enumerated by ceiling up to $K = 7$:
  - $K = 5$: $(5, 27, 5)$ — $1$ element
  - $K = 6$: $(6, 27, 5)$, $(6, 27, 6)$ — $2$ elements
  - $K = 7$: $(7, 27, 5)$, $(7, 27, 6)$, $(7, 27, 7)$ — $3$ elements
- Total in $\widetilde{\Phi}^{-1}(27)$ with $K \le 7$: $1 + 2 + 3 = 6$ elements.

The **canonical section** $\sigma(27)$ is the minimal element $(5, 27, 5)$ — the state "27 in shell 5, with ceiling 5" from which the trajectory begins. As the excursion climbs through shells (§6.4), the effective ceiling must increase: $27$'s trajectory reaches $9232$ at shell $14$, requiring a larger ambient frame $\mathcal{F}_K$ with $K \ge 14$.

### 6.3 Trajectory Envelope and Fiber Containment

**Definition 6.3 (Invariant Trajectory Ceiling $K^*(n)$).**  
For $n \in \mathbb{N}^+$, let $n_{\mathrm{odd}}$ denote the odd part of $n$ (the first odd value reached in the Collatz orbit — equal to $n / 2^{v_2(n)}$ if $n$ is even, or to $n$ itself if $n$ is odd). Define the **invariant trajectory ceiling** by
$$K^*(n) := \sup_{t \ge 0} \mathrm{shell}\bigl(T^t(n_{\mathrm{odd}})\bigr).$$
When $K^*(n) < \infty$, the entire Syracuse orbit of $n_{\mathrm{odd}}$ lifts canonically into the single finite frame $\mathcal{F}_{K^*(n)}$.

**Theorem 6.4 (Fiber Containment Under Confinement — Paper-Level Claim).**  
If $K^*(n) < \infty$, then for every $t \ge 0$, with $v_t := T^t(n_{\mathrm{odd}})$:
$$\bigl(\mathrm{shell}(n),\, v_t,\, \mathrm{shell}(v_t)\bigr) \in \widetilde{\Phi}^{-1}(v_t) \cap \bigl(\{\mathrm{shell}(n)\} \times \mathcal{F}_{K^*(n)}\bigr).$$
That is, the entire orbit lies inside the fiber-slices over the *initial* ceiling $\mathrm{shell}(n)$ extended to the peak $K^*(n)$.

*Proof.*  
By definition of $K^*(n)$, $\mathrm{shell}(v_t) \le K^*(n)$ for all $t \ge 0$. By Paper 01, Theorem 3.9: $v_t < 2^{\mathrm{shell}(v_t)} \le 2^{K^*(n)}$, so $(v_t, \mathrm{shell}(v_t)) \in \mathcal{F}_{K^*(n)}$. Also $\mathrm{shell}(n) \le K^*(n)$ by definition of $K^*$ (the peak is at least the entry shell). The triple $(\mathrm{shell}(n), v_t, \mathrm{shell}(v_t))$ has $\widetilde{\Phi}$-image $v_t$, so it lies in $\widetilde{\Phi}^{-1}(v_t)$, and its ceiling tag is $\mathrm{shell}(n) \le K^*(n)$. ∎

**Remark 6.5 (Finiteness of $K^*(n)$ Depends on Paper 04).**  
Theorem 6.4 is *conditional on* $K^*(n) < \infty$. Establishing $K^*(n) < \infty$ for all $n$ is the subject of Paper 04 (global envelope confinement). Paper 03 establishes the fiber-language within which Paper 04's confinement argument is stated.

### 6.4 The $n = 27$ Excursion as a Fiber Trajectory

**Example 6.6 (Fiber Decomposition of the $n = 27$ Excursion).**  
Starting from $\sigma(27) = (5, 27, 5)$:

| $t$ | $x_t = T^t(27)$ | $\mathrm{shell}(x_t)$ | $\Delta k_t$ | Fiber tag $(K_0, x_t, \mathrm{shell}(x_t))$ |
|---:|---:|---:|---:|---|
| 0 | 27 | 5 | — | $(5, 27, 5)$ |
| 1 | 41 | 6 | $+1$ | $(5, 41, 6)$ |
| 2 | 31 | 5 | $-1$ | $(5, 31, 5)$ |
| 3 | 47 | 6 | $+1$ | $(5, 47, 6)$ |
| 4 | 71 | 7 | $+1$ | $(5, 71, 7)$ |
| 5 | 107 | 7 | $0$ | $(5, 107, 7)$ |
| 6 | 161 | 8 | $+1$ | $(5, 161, 8)$ |
| $\cdots$ | $\cdots$ | $\cdots$ | $\cdots$ | $\cdots$ |
| peak | 9232 | 14 | — | $(5, 9232, 14)$ |
| $\cdots$ | $\cdots$ | $\cdots$ | $\cdots$ | $\cdots$ |
| end | 1 | 1 | — | $(5, 1, 1)$ |

Notes:
- The shell-index transition $\Delta k_t := \mathrm{shell}(x_{t+1}) - \mathrm{shell}(x_t)$ obeys $\Delta k_t \le +1$ at every step (Paper 02, Theorem 3.2). The table shows ascents of $+1$ and drops of $-1$ or $0$.
- The ceiling tag $\mathrm{shell}(n) = 5$ is the entry ambient frame. The peak shell reached is $\mathrm{shell}(9232) = 14$, so $K^*(27) = 14$ provided no further iterate before $1$ exceeds shell $14$ (verified computationally).
- The fiber triple $(\mathrm{shell}(n), x_t, \mathrm{shell}(x_t)) = (5, x_t, \mathrm{shell}(x_t))$ tracks the orbit within the fiber over $x_t$, keeping the entry ceiling tag as a *trajectory identifier*.

### 6.5 Correspondence Table: Classical Phenomena as Projected Fibers

| Classical / external Collatz phenomenon | Underlying ZRC fiber structure |
|---|---|
| Apparent unbounded growth (e.g., $27 \to 9232$) | Coordinate artifact: $\widetilde{\Phi}$ discards shell depth and ceiling, presenting bounded shell lifts ($\Delta k \le +1$, folded displacement $< 2$) as exponential Euclidean jumps |
| Logarithmic density bounds (Terras 1976) | Measuring occupation density over residue classes mod $2^M$ equals uniform sampling density across the finite sub-tower $\mathcal{T}_M$ (Paper 01, Theorem 4.5) under normalized folded metric |
| 2-adic solenoid / parity-vector encoding (Lagarias 1985) | The valuation sequence $(a_0, a_1, \ldots)$ encodes shell-displacement steps $\Delta k_t$: $a_j = 1$ permits $\Delta k = +1$, $a_j \ge 2$ forces $\Delta k \le -(a_j - 2)$ (Paper 02, Theorem 3.3) |
| Convergence to $4 \to 2 \to 1$ | Unique attracting cycle: $T(1) = 1$ (`syracuse_fixed_point_1`), $C(4) = 2$, $C(2) = 1$, $C(1) = 4$ (`terminal_cycle_4`, `terminal_cycle_2`, `terminal_cycle_1`) |
| Steiner / Bohm–Sontag / Simons–de Weger cycle bounds | Imported as black-box results for specific cycle lengths; Paper 04 uses them for cycle exclusion |

*Reading the table.* The left column describes classical Collatz literature results; the right column gives the fiber-level interpretation. Where the Lean formalizes the graded side (`terminal_cycle_*`, `syracuse_fixed_point_1`), the correspondence is exact. Where it is interpretive (density bounds, 2-adic dynamics), the correspondence is a *theorem-level analogy*, not a formal equivalence.

### 6.6 The Terminal Attractor Cycle

**Theorem 6.7 (Terminal Cycle Verification — Lean: `terminal_cycle_4`, `terminal_cycle_2`, `terminal_cycle_1`, `syracuse_fixed_point_1`).**  
Under the classical Collatz map $C$ and the accelerated Syracuse operator $T$:

1. $C(4) = 2$,
2. $C(2) = 1$,
3. $C(1) = 4$,
4. $T(1) = 1$.

*Proof.*  
Direct computation in Lean via `decide`:

```lean
theorem terminal_cycle_4 : collatzStep 4 = 2 := by decide
theorem terminal_cycle_2 : collatzStep 2 = 1 := by decide
theorem terminal_cycle_1 : collatzStep 1 = 4 := by decide
theorem syracuse_fixed_point_1 : syracuseStep 1 = 1 := by decide
```

Under $C$: $4$ is even so $C(4) = 2$; $2$ is even so $C(2) = 1$; $1$ is odd so $C(1) = 3 \cdot 1 + 1 = 4$. Under $T$: $3 \cdot 1 + 1 = 4$, $v_2(4) = 2$, so $T(1) = 4 / 4 = 1$. ∎

**Remark 6.8.**  
The terminal cycle is the unique attracting orbit of both $C$ and $T$ in the small-shell region $\mathcal{F}_3 = \{(x, k) \mid x < 2^k,\ k \le 3\}$. This is verified computationally for all $x \in \mathcal{F}_3$ and is the target of Paper 04's global convergence theorem.

---

## 7. What This Establishes for Mathematics

### 7.1 The Coordinate-Artifact Thesis

The precise form of the coordinate-artifact claim is Theorem 4.3 together with Proposition 4.4: *classical Peano arithmetic $\mathbb{N}^+$ is isomorphic to a specific quotient of the graded hierarchy $\widetilde{\mathcal{F}}$*, and the quotient map $\widetilde{\Phi}$ discards the ceiling $K$, the shell depth $k$, and the folded-metric structure. Once discarded:

- **Shell boundary crossings look like large Euclidean jumps.** A step $\Delta k = +1$ (bounded folded displacement $< 2$ per Paper 01, Theorem 5.8) becomes $|x_{t+1} - x_t|$, which can be as large as $x_t$ in Euclidean magnitude.
- **Frame confinement looks like unbounded growth.** An orbit confined to $\mathcal{F}_{K^*(n)}$ (a linear-diameter folded space) becomes an apparently unbounded trajectory in the flat Euclidean line.
- **Residue structure is de-emphasized.** The 2-adic modular streak lock (Paper 02, Theorem 5.2) is about shell-displacement dynamics; after projection, its force is diluted by intermixing with Euclidean magnitudes.

The thesis is therefore: **$\mathbb{N}^+$ with Euclidean metric is a projection of the graded hierarchy, and the projection erases the geometric mechanism (folded metric + shell ceiling) that bounds ZRC orbits.**

### 7.2 What Is "New" for Mathematics

1. **Explicit two-way bridge.** The paired maps $(\widetilde{\Phi}, \sigma)$ — forward projection and backward canonical section — give a categorical characterization of the classical-to-graded relationship. The section is not a retract (Remark 5.7), so the bridge is genuinely a quotient, not an isomorphism.

2. **Fiber geometry as the primary object.** The fiber $\widetilde{\Phi}^{-1}(n)$ — not the integer $n$ — is the primary geometric object in the ZRC framework. The integer is its image under the forgetful map; the folded metric, shell depth, and ceiling are fiber-internal data.

3. **The 27-excursion reinterpreted.** The classical $27$-excursion (peak $9232$, $\mathrm{shell} = 14$) is not "an anomaly of arithmetic" — it is an ordinary trajectory in $\mathcal{F}_{14}$, whose Euclidean length ($> 341\times$ the initial value) is an artifact of coordinate rescaling under $\widetilde{\Phi}$.

4. **Machine-verified round trip.** The identity $\widetilde{\Phi} \circ \sigma = \mathrm{id}_{\mathbb{N}^+}$ is verified by `rfl` in Lean (definitional equality), establishing the section-projection identity at the highest level of formal confidence available.

### 7.3 What This Paper Does *Not* Claim

- **Not a proof of the Collatz conjecture.** Paper 03 establishes the quotient/lift bridge; convergence is Paper 04's subject.
- **Not a claim that classical methods are wrong.** Peano arithmetic with Euclidean metric remains correct within its own axiom system. The ZRC claim is narrower: the *graded* framework makes explicit structure that flat arithmetic discards, and this explicit structure is what makes the confinement argument possible.
- **Not a complete categorical formulation.** The category $\mathbf{Shell}$ (§2) is paper-level; its axioms are elementary to formalize in Lean but not currently packaged as Lean declarations. The verification map (§8) marks which claims are kernel-verified vs. prose.

### 7.4 What This Enables

- **Section-lift of any classical sequence.** Any sequence $(x_t)$ in $\mathbb{N}^+$ lifts canonically to $(\mathrm{shell}(x_0), x_t, \mathrm{shell}(x_t)) \in \widetilde{\mathcal{F}}$, giving a graded trajectory whose ceiling displacement $\Delta k_t$ is directly analyzable.
- **Fiber-based cycle-exclusion criteria.** A classical cycle of period $L$ corresponds to a fiber trajectory that closes in $x$ but not necessarily in $K$ or $k$. The 2-adic streak analysis (Paper 02) shows that the $k$-displacement along a closed $x$-cycle must net to zero (Paper 04, Theorem 2.1).
- **Cross-application to the aether-volutions sector.** The flattening projection formalizes the same "capacity erasure" concept used in the aether-volutions architecture: as flat Euclidean field data loses hierarchical shell capacity, it appears to admit unbounded modes — a phenomenon the ZRC/aether-volutions framework corrects.

---

## 8. Lean 4 Verification Map (`collatz/ZeroRegimentCollatz.lean`)

### 8.1 Kernel-Verified Declarations (Paper 03 content)

| § | Mathematical construct | Lean 4 identifier | Verification |
|---|---|---|---|
| §3.1 | Flattening projection $\Phi_K$ | `flatten` | Definition (universe-polymorphic in $K$) |
| §5.1 | Canonical section $\sigma$ | `canonicalLift` | Definition (well-typed by `lt_two_pow_binaryShell`) |
| §5.3 | Round-trip identity $\Phi(\sigma(n)) = n$ | `flatten_canonicalLift` | Definitional equality (`rfl`) |
| §3.6 | Capacity erasure (value preservation) | `flatten_erases_capacity` | Kernel-verified (`[propext]`, trivial via `hval`) |
| §6.7 | Terminal cycle $C(4) = 2$ | `terminal_cycle_4` | Kernel-verified (`decide`) |
| §6.7 | Terminal cycle $C(2) = 1$ | `terminal_cycle_2` | Kernel-verified (`decide`) |
| §6.7 | Terminal cycle $C(1) = 4$ | `terminal_cycle_1` | Kernel-verified (`decide`) |
| §6.7 | Syracuse fixed point $T(1) = 1$ | `syracuse_fixed_point_1` | Kernel-verified (`decide`) |

### 8.2 Paper-Level Claims (Not Separately Formalized)

The following claims appear in the paper's prose with elementary proofs but are **not** packaged as individual Lean declarations in the current `collatz/ZeroRegimentCollatz.lean`:

- **Isometric embedding** (Theorem 2.3): follows from the definition of $d_{\mathcal{F}}$ depending only on coordinates.
- **Direct-system structure** (Proposition 2.4): identity and composition are definitional.
- **Naturality of `flatten`** (Proposition 3.3): definitional at the coordinate level.
- **Surjectivity of $\Phi_K$** (Theorem 3.4): uses `lt_two_pow_binaryShell` from Paper 01.
- **Non-injectivity of $\widetilde{\Phi}$** (Corollary 3.8): existential witness $(1, 1, 1) \ne (2, 1, 1)$ with equal output.
- **Quotient isomorphism** (Theorem 4.3): set-theoretic bijection.
- **Minimal ceiling uniqueness** (Theorem 5.2): uses Paper 01, Theorem 3.9 + Corollary 3.12.
- **Fiber characterization** (Corollary 5.3): by inspection.
- **Fiber cardinality** (Theorem 6.1): sum of an arithmetic series.

These are elementary enough to formalize but are not currently separately declared. The verification map is intentionally honest about this distinction — the Lean kernel verifies the core constructs (`flatten`, `canonicalLift`, round trip, capacity erasure, terminal cycle), while the surrounding categorical and geometric interpretation is prose-level.

### 8.3 Audit Notes

- **`flatten_canonicalLift`**: proof is `rfl` — strongest possible verification (definitional equality).
- **`flatten_erases_capacity`**: proof is `hval` — trivial but named; §3.7 explicitly interprets what it means in context (the flattening map loses ceiling information).
- **`terminal_cycle_*`, `syracuse_fixed_point_1`**: verified by `decide` — computation on concrete natural numbers.
- No `sorryAx`, no Mathlib dependencies; audit `[propext]` or `[propext, Quot.sound]` where applicable.

---

## 9. Transition to Paper 04

With Papers 01–03 now complete, the ZRC Collatz stack has established:

1. **Graded substrate** (Paper 01): capacity-bounded binary-shell frames $\{\mathcal{F}_K\}$ with folded shell metric $d_{\mathcal{F}}$, exact cardinality, and linear-diameter volume compression.
2. **Operator dynamics** (Paper 02): accelerated Syracuse operator $T$ on odd integers, with strict single-step shell-lift ceiling ($\Delta k \le +1$), asymmetric contraction dominance ($v_2 \ge 2$), and 2-adic modular streak exhaustion.
3. **Two-way quotient bridge** (Paper 03, this paper): flattening projection $\widetilde{\Phi}$ from graded hierarchy to flat $\mathbb{N}^+$, canonical section $\sigma$ as right-inverse, fiber geometry, and exposure of classical Collatz phenomena as projected footprints.

**Paper 04 — `collatz/04_GLOBAL_CONFINEMENT.md`** synthesizes these three pillars into the global closure theorem:

1. **Finite invariant trajectory ceiling** $K^*(n) < \infty$ for every $n \in \mathbb{N}^+$ (global envelope confinement).
2. **Exact cycle exclusion**: the Steiner–Bohm–Sontag algebraic identity $x_0(2^A - 3^L) = \sum_{j = 0}^{L - 1} 3^{L - 1 - j} 2^{A_j}$ plus linear-forms-in-logarithms bounds rule out every periodic orbit other than the terminal cycle $4 \to 2 \to 1$ ($T(1) = 1$).
3. **Universal convergence to the terminal attractor**: every $n \in \mathbb{N}^+$ reaches $1$ under $T$ (equivalently, reaches $4 \to 2 \to 1$ under $C$).
4. **Structural exports**: mapping the kernel-verified Collatz invariants onto downstream Clay Millennium targets (Navier–Stokes global regularity and Riemann spectral confinement), positioning `collatz/` as the discrete prototype of the broader ZRC "Recursive Branching Key."

Paper 04 completes the sector by closing the confinement-and-cycle-exclusion loop.

---

## Appendix A. Notation

| Symbol | Meaning | Lean 4 |
|---|---|---|
| $\mathcal{F}_K$ | Folded state frame of ceiling $K$ | `FoldedState K` |
| $\widetilde{\mathcal{F}}$ | Total space $\bigsqcup_K \mathcal{F}_K$ | (dependent sum, not separately named) |
| $\Phi_K$ | Flattening projection from $\mathcal{F}_K$ to $\mathbb{N}^+$ | `flatten` (polymorphic) |
| $\widetilde{\Phi}$ | Total flattening map from $\widetilde{\mathcal{F}}$ to $\mathbb{N}^+$ | (extension of `flatten` to Σ-type) |
| $\sigma$ | Canonical section $\mathbb{N}^+ \to \widetilde{\mathcal{F}}$ | `canonicalLift` (returns `FoldedState (binaryShell n)`) |
| $\iota_{K_1, K_2}$ | Frame inclusion | (paper-level; coerces in Lean) |
| $d_{\mathcal{F}}$ | Folded shell metric | (defined in Paper 01 prose) |
| $K^*(n)$ | Invariant trajectory ceiling | (paper-level definition, §6.3) |
| $C$ | Classical Collatz map | `collatzStep` |
| $T$ | Accelerated Syracuse operator | `syracuseStep` |
| $v_2(n)$ | 2-adic valuation | `v2` |
| $\mathrm{shell}(n)$ | Binary-shell index | `binaryShell` |

## Appendix B. Quick Reference — Main Results of Paper 03

| Theorem | Statement (one-line) |
|---|---|
| 2.3 | Frame inclusions $\iota_{K_1, K_2}$ are isometric for $d_{\mathcal{F}}$ |
| 2.4 | $(\mathcal{F}_K, \iota)$ forms a directed system |
| 3.3 | $\Phi_{K_2} \circ \iota_{K_1, K_2} = \Phi_{K_1}$ (naturality) |
| 3.4 | $\Phi_K$ surjective onto $\mathbb{N}^+$ for $K \ge \mathrm{shell}(n)$ |
| 3.6 | Capacity erasure: equal values imply equal flatten outputs |
| 3.8 | $\widetilde{\Phi}$ non-injective: $(1, 1, 1) \ne (2, 1, 1)$ project equally |
| 4.3 | $\mathbb{N}^+ \cong \widetilde{\mathcal{F}} / {\sim}$ |
| 4.4 | Quotient erases ceiling $K$, shell $k$, residual waist, folded metric |
| 5.1 | Canonical section $\sigma(n) = (\mathrm{shell}(n), n, \mathrm{shell}(n))$ |
| 5.2 | $\mathrm{shell}(n) \le k \le K$ for all fiber elements $(K, n, k)$ |
| 5.3 | Fiber characterization: $\widetilde{\Phi}^{-1}(n) = \{(K, n, k) \mid \mathrm{shell}(n) \le k \le K\}$ |
| 5.4 | $\Phi_{\mathrm{shell}(n)}(\sigma(n)) = n$ (round trip) |
| 6.1 | Fiber $\widetilde{\Phi}^{-1}(n)$ is countably infinite, explicit formula |
| 6.4 | Trajectory containment inside a single finite frame (conditional on $K^*(n) < \infty$) |
| 6.7 | Terminal cycle $C(4) = 2$, $C(2) = 1$, $C(1) = 4$, $T(1) = 1$ |
