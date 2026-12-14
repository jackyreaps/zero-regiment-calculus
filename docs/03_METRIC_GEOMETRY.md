# 03. Zero-Regiment Metric Geometry: Polarization Defect, Non-Bilinearity, and Ultrametric Gluing Slack

**Author:** James Dean (JackyReaps) (`X-files` Foundational Mathematics & Physics Sector)  
**Date:** December 2026  
**Foundation Reference:** *Zero-Regiment Calculus* ([DOI: 10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436))  
**Lean 4 Verification:** [`../ZeroRegimentMetricGeometry.lean`](../ZeroRegimentMetricGeometry.lean) (`leanprover/lean4:v4.14.0` core, `sorry`-free)

---

## Preamble

The base module of ZRC established that balanced triadic registers — the alphabet $\mathbb{T} = \{-1, 0, +1\}$ — carry a curved norm $\|u\|_\Delta^2 = \sum_i (u_i^2 + \mathbb{1}_{u_i \neq 0} \Delta)$ whose parallelogram discrepancy is exactly $n(3 + 3\Delta)$. This module makes three sharp structural consequences precise:

1. **The polarization identity fails additivity** (§1). Classical Euclidean geometry recovers the inner product $\langle u, v \rangle$ from $\frac{1}{4}(\|u+v\|^2 - \|u-v\|^2)$; here, the polarization numerator **$P_\Delta(u, v)$ is non-additive in its first argument**, with an exact defect $-n(3 + 3\Delta)$. This is the algebraic obstruction behind the parallelogram discrepancy — not just a geometric curiosity, but a violation of bilinearity.

2. **No inner product represents $\|u\|_\Delta^2$** (§2). For $\Delta \ne -1$, there is no Euclidean squared norm agreeing with $\|u\|_\Delta^2$ on $\mathbb{T}^n$. This bars isometric embedding into any flat inner-product tensor space.

3. **Ultrametric and Archimedean spaces cannot be interpolated across** (§3). Two fibers separated by more than radius $r$ cannot both contain a point within $r$ of an interpolating midpoint. This formalizes the intuition that fragmented $p$-adic fibers cannot be glued by Archimedean interpolation — a foundational claim made precise.

The consequences bear on local-to-global gluing in field theory (which tries to reconstruct a global space by assembling local pieces) and on the structure of fragmented arithmetic (which treats integer factorizations as independent prime-power fibers).

---

## 1. Polarization Residual and Non-Bilinearity on $\mathbb{T}^n$

### 1.1 Setup

On $\mathbb{T}^n = \{-1, 0, +1\}^n$, let $\oplus, \ominus$ be the componentwise balanced ternary operations (see base paper §5.1). For the curved squared norm
$$\|u\|_\Delta^2 := \sum_{i=1}^n \bigl( u_i^2 + \mathbb{1}_{u_i \ne 0}\,\Delta \bigr),$$
define the **polarization numerator**:
$$P_\Delta(u, v) := \|u \oplus v\|_\Delta^2 - \|u \ominus v\|_\Delta^2.$$

### 1.2 Classical expectation

In any Euclidean inner-product space, the polarization identity
$$4 \langle u, v \rangle = \|u + v\|^2 - \|u - v\|^2$$
recovers the inner product from the squared norm. The recovered $\langle \cdot, \cdot \rangle$ is *bilinear* — in particular, it is additive in the first argument:
$$P(u + w, v) = P(u, v) + P(w, v), \qquad P(u, v) = 2 P(u, v) \text{ at } u = w.$$
The last equation, $P(2u, v) = 2 P(u, v)$, is the "doubling invariance" that bilinearity implies.

### 1.3 Theorem 1.1 — Polarization Non-Additivity

**Theorem** (`multi_trit_polarization_defect_linear`). For $u = v = (+1, +1, \dots, +1) \in \mathbb{T}^n$, every $n \in \mathbb{N}$, and every $\Delta \in \mathbb{Z}$:
$$P_\Delta(u \oplus u, v) - 2\,P_\Delta(u, v) = -n(3 + 3\Delta).$$

*Proof.* Compute coordinate-by-coordinate. On a single coordinate with $u_i = v_i = +1$:
- $u_i \oplus v_i = (+1) \oplus (+1) = -1$, so $\|{-1}\|_\Delta^2 = 1 + \Delta$.
- $u_i \ominus v_i = (+1) \ominus (+1) = 0$, so $\|0\|_\Delta^2 = 0$.

Thus $P_\Delta(+1, +1) = (1 + \Delta) - 0 = 1 + \Delta$.

For the doubled first argument $u_i \oplus u_i = (-1)$:
- $(-1) \oplus (+1) = 0$, so $\|0\|_\Delta^2 = 0$.
- $(-1) \ominus (+1) = (-1) \oplus (-1) = +1$, so $\|{+1}\|_\Delta^2 = 1 + \Delta$.

Thus $P_\Delta(-1, +1) = 0 - (1 + \Delta) = -(1 + \Delta)$.

The defect per coordinate is
$$P_\Delta(-1, +1) - 2\,P_\Delta(+1, +1) = -(1 + \Delta) - 2(1 + \Delta) = -3(1 + \Delta).$$
Summing over all $n$ coordinates:
$$P_\Delta(u \oplus u, v) - 2\,P_\Delta(u, v) = -3n(1 + \Delta) = -n(3 + 3\Delta). \quad \blacksquare$$

**Interpretation.** The doubling invariance is the simplest additivity test that any bilinear form must pass. The ZRC curved norm fails it by an exact linear amount in $n$. The defect is zero *if and only if* $\Delta = -1$ (a special case where the curvature offset exactly cancels the ternary wrapping). For $\Delta = 0$ (flat balanced ternary), the defect is $-3n$, which is nonzero for every $n \ge 1$ — the flat triadic alphabet is *already* non-Euclidean.

**Why this is stronger than the parallelogram discrepancy.** The parallelogram law is one equation that a squared norm must satisfy; the polarization defect is another. But the polarization defect is *algebraic* — it is a violation of additivity, which any bilinear form must satisfy regardless of the metric context. The parallelogram discrepancy can sometimes be patched by restricting the domain or adding a linear correction; the polarization defect cannot — it is a strict violation of bilinearity, not a mere metric anomaly.

**Lean 4 witnesses.** `single_trit_polarization_defect` (per-coordinate) and `multi_trit_polarization_defect_linear` (multi-trit aggregation).

---

## 2. Impossibility of Euclidean Inner-Product Representation

### 2.1 Theorem 2.1 — No Euclidean Norm Represents $\|u\|_\Delta^2$

**Theorem** (`no_euclidean_inner_product_for_triadic_norm`). For every register dimension $n \ge 1$ and every curvature defect $\Delta \ne -1$, there exists **no** squared norm $N : \mathbb{T}^n \to \mathbb{Z}$ such that:
1. $N(z) = \|z\|_\Delta^2$ for all $z \in \mathbb{T}^n$ (agreement with ZRC norm), and
2. $N(x \oplus y) + N(x \ominus y) = 2\,N(x) + 2\,N(y)$ for all $x, y \in \mathbb{T}^n$ (parallelogram law).

*Proof.* Suppose toward a contradiction that such $N$ exists. Then condition (2) applied to $x = y = (+1, \dots, +1)$ yields
$$N(u \oplus v) + N(u \ominus v) = 2N(u) + 2N(v).$$
By condition (1), $N$ agrees with $\|\cdot\|_\Delta^2$, so the left side is $\|u \oplus v\|_\Delta^2 + \|u \ominus v\|_\Delta^2$ and the right side is $2\|u\|_\Delta^2 + 2\|v\|_\Delta^2$. The parallelogram discrepancy from the base paper (§5.2) is
$$(2\|u\|_\Delta^2 + 2\|v\|_\Delta^2) - (\|u \oplus v\|_\Delta^2 + \|u \ominus v\|_\Delta^2) = n(3 + 3\Delta).$$
For $n \ge 1$ and $\Delta \ne -1$, this is nonzero — contradicting the assumed equality. $\blacksquare$

### 2.2 Why this is a genuine obstruction

Classical linear algebra says: every inner-product space has a Euclidean squared norm, and every finite-dimensional subspace of an inner-product space is itself Euclidean. If $\|u\|_\Delta^2$ could be realized as such a norm on $\mathbb{T}^n$ (with $\oplus, \ominus$ as the addition/subtraction), then the whole machinery of classical Euclidean geometry — orthogonal projections, Gram–Schmidt, spectral theory, tensor products — would apply. Theorem 2.1 says it cannot. The obstruction is not a technical restriction on embeddings; it is a *positive* impossibility — no Euclidean norm agreeing with $\|\cdot\|_\Delta^2$ can exist.

**Consequence for local-to-global arguments.** Classical field theory tries to embed local (shell-level) geometry into a global (tensor-product) Euclidean space. If the local geometry is triadic with $\Delta \ne -1$, then by Theorem 2.1 no such embedding exists — the *preservation of the local norm* is impossible. The classical proof pipeline must either abandon the local norm (patch by external constants) or abandon Euclidean embedding (use non-flat geometry). Neither option is available inside a constructive shell-bounded framework.

**Lean 4 witness.** `no_euclidean_inner_product_for_triadic_norm`.

---

## 3. Ultrametric–Archimedean Gluing Slack

### 3.1 Setup

An **ultrametric** space $(X, d)$ is a symmetric metric obeying the *strong* triangle inequality:
$$d(x, z) \le \max\bigl(d(x, y),\, d(y, z)\bigr).$$
Ultrametric spaces arise naturally in $p$-adic analysis: the $p$-adic metric on $\mathbb{Q}$ is ultrametric, and the ring of $p$-adic integers $\mathbb{Z}_p$ is a complete ultrametric space.

An **Archimedean** metric obeys the ordinary triangle inequality $d(x, z) \le d(x, y) + d(y, z)$ — the standard case in $\mathbb{R}^n$.

Fragmented $p$-adic analyses often try to *glue* ultrametrically separated prime fibers by Archimedean interpolation. This theorem makes the impossibility precise.

### 3.2 Theorem 3.1 — Gluing Slack

**Theorem** (`ultrametric_archimedean_gluing_slack`). Let $(X, d)$ be a symmetric ultrametric space. Let $p_1, p_2, \text{mid} \in X$ and $r \in \mathbb{N}$ satisfy:
- $d(x, y) = d(y, x)$ for all $x, y \in X$ (symmetry);
- $d(x, z) \le \max(d(x, y), d(y, z))$ for all $x, y, z \in X$ (ultrametric inequality);
- $d(p_1, p_2) > r$ (fibers are separated by more than radius $r$);
- $d(p_1, \text{mid}) \le r$ (interpolant near $p_1$).

Then
$$d(p_2, \text{mid}) > r.$$

*Proof.* By contradiction. Suppose $d(p_2, \text{mid}) \le r$. By symmetry, $d(\text{mid}, p_2) \le r$ as well. Apply the ultrametric inequality at $p_1, \text{mid}, p_2$:
$$d(p_1, p_2) \le \max\bigl(d(p_1, \text{mid}),\, d(\text{mid}, p_2)\bigr) \le \max(r, r) = r,$$
contradicting $d(p_1, p_2) > r$. $\blacksquare$

### 3.3 Interpretation

The ultrametric inequality is *stronger* than the ordinary triangle inequality — the maximum, not the sum, controls the composition. This means: a point cannot be "close to both" ultrametrically separated fibers. If it is within radius $r$ of $p_1$, it must be strictly farther than $r$ from $p_2$.

This formalizes the intuition that **Archimedean interpolation across ultrametrically separated prime fibers is impossible**: there is no "midpoint" that smoothly connects two ultrametrically distant points. The classical Diophantine proof pipeline often *needs* such an interpolation (to compare local $p$-adic data with global real data), and this theorem explains why it must either break the shell structure or import non-effective constants.

**Lean 4 witness.** `ultrametric_archimedean_gluing_slack`.

---

## 4. What This Module Adds to Mathematics

### 4.1 To metric geometry

Classical geometry has a well-developed theory of *which* norms come from inner products (Jordan–von Neumann: a norm comes from an inner product iff the parallelogram law holds). The ZRC triadic norms (*i.e.*, $\|\cdot\|_\Delta^2$ on $\mathbb{T}^n$) are the first explicitly constructed, machine-verified counterexamples whose violation of the parallelogram law grows *linearly* in a structural parameter $n$. Earlier counterexamples (like the $\ell_\infty$ norm) are well-known, but they are not connected to a natural family of *finite* combinatorial structures arising from a specific arithmetic — the triadic alphabet $\mathbb{T}$ is the balanced trit of Peircean logic and Setun computing, not an arbitrary choice.

The polarization non-additivity theorem (§1.3) is stronger than the parallelogram discrepancy, because it eliminates even the *possibility* of an inner product that patch the parallelogram law — polarization must be bilinear, and bilinearity requires additivity. Non-additivity is a strict algebraic obstruction.

### 4.2 To $p$-adic and fragmented arithmetic

The ultrametric–Archimedean gluing slack theorem (§3.1) is a precision instrument for analyzing *why* classical proofs of Diophantine bounds must import padding constants. The intuition — "Archimedean midpoint cannot bridge ultrametric separation" — is folklore in $p$-adic analysis, but the exact statement with radius parameters and the formalized proof gives a machine-checked basis for the claim.

The theorem's philosophical content: the *inability to smoothly glue ultrametric fibers* is the same structural defect that ZRC identifies with classical projection. Classical analysis smooths it over with padding; ZRC recognizes the defect as structural and works with the shell-boundary structure explicitly.

### 4.3 To the base calculus

The two obstructions — polarization defect and gluing slack — are not just isolated results. They are the *metric* form of the same anti-fragmentation principle that appears arithmetically in Theorem 4.1 (valuation conservation) of the base paper. In arithmetic form: valuations of a fixed integer cannot fragment past a shell-bounded ceiling. In metric form: ultrametrically separated fibers cannot be glued by Archimedean interpolation. Both are conservation laws that classical analysis does not enforce; ZRC enforces them by construction.

---

## 5. Verification Map

| Paper § | Theorem | Lean 4 declaration |
|---|---|---|
| §1.1 | Single-trit polarization defect | `single_trit_polarization_defect` |
| §1.1 | Multi-trit polarization non-additivity | `multi_trit_polarization_defect_linear` |
| §2.1 | No Euclidean inner product represents $\|\cdot\|_\Delta^2$ | `no_euclidean_inner_product_for_triadic_norm` |
| §3.2 | Ultrametric–Archimedean gluing slack | `ultrametric_archimedean_gluing_slack` |
