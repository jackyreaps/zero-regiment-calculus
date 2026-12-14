# 02. Zero-Regiment Operator Theory: Leibniz Shift Algebra, Summation by Parts, and Iterated Shell Transitions

**Author:** James Dean (JackyReaps) (`X-files` Foundational Mathematics & Physics Sector)  
**Date:** December 2026  
**Foundation Reference:** *Zero-Regiment Calculus* ([DOI: 10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436))  
**Lean 4 Verification:** [`../ZeroRegimentOperatorTheory.lean`](../ZeroRegimentOperatorTheory.lean) (`leanprover/lean4:v4.14.0` core, `sorry`-free)

---

## 0. Executive Summary

This document formalizes the **operator algebra** of Zero-Regiment Calculus. Where the base paper establishes that the regiment derivative $\mathcal{D}_{\mathcal{R}}$ is total, exact, and satisfies a discrete fundamental theorem, this document establishes the *algebraic structure* of the operator system: how $\mathcal{D}_{\mathcal{R}}$ composes with itself, how forward shifts interact with derivatives, how summation by parts works, and how shell-coupled geometric obstructions scale under iterated transitions.

The Lean module `ZeroRegimentOperatorTheory.lean` imports the base module and adds eight theorems across four sections:

1. **Numerator shift identity and Leibniz rule** — ∂₀-shifted, division-free and division-based forms.
2. **Summation by parts** — the discrete integration-by-parts identity for shell integrals.
3. **Iterated $\partial_0^m$** — the exact level-and-value advancement law and its differential scaling consequence.
4. **Shell-coupled triadic divergence** — the exponential amplification of the metric obstruction across shells.

The narrative below explains *why each theorem is interesting*, *what classical result it generalizes or replaces*, and *what consequences follow for the broader project*.

---

## 1. The Structural Divergence from Classical Jackson $q$-Calculus

### 1.1 First, the identification

The regiment derivative $\mathcal{D}_{\mathcal{R}} F(k) = \frac{F(k+1) - F(k)}{S_k(b-1)}$ looks, at a glance, like a scaled version of the classical Jackson $q$-derivative

$$D_q f(x) = \frac{f(qx) - f(x)}{(q-1)x}$$

Identify $x = S_k$ and $q = b$; then $qx = b S_k = S_{k+1}$ and $(q - 1)x = (b - 1)S_k = \Delta S_k$. So

$$\mathcal{D}_{\mathcal{R}} F(k) = D_q f(S_k)\big|_{q = b}$$

This identification is *exact at the level of formulas* and means that every Jackson $q$-calculus theorem transfers shell-by-shell to ZRC. If you want to know when a Jackson $q$-derivative identity applies, substitute $x \to S_k$, $q \to b$, and you have the ZRC statement.

### 1.2 Then, the four structural divergences

The identification is *not* a reduction. ZRC differs from classical $q$-calculus in four precise ways, and these four divergences are what make ZRC a new object rather than a sub-instance of the classical theory.

**Divergence 1 — Zero-free bounded substrate vs. zero-inclusive field.**

Classical $q$-calculus is developed over $\mathbb{R}$ or $\mathbb{C}$, on the geometric lattice $\{q^n : n \in \mathbb{Z}\} \cup \{0\}$. Zero sits in the substrate. Functions can be evaluated at $0$, and $f(q \cdot 0) - f(0) = 0$ is a valid statement. The classical theory is developed in a *field* — so division by $(q-1)$ is available everywhere except at $q = 1$.

ZRC restricts every state to a finite, zero-free integer interval $\mathcal{S}_k = \{1, 2, \dots, S_0 b^k\}$ with $0 \notin \mathcal{S}_k$. Functions in ZRC cannot be evaluated at zero; the "division by zero" case simply does not arise. This is not a restriction — it is a *removal of a pathology*.

**Divergence 2 — No $q \to 1$ limit.**

Classical $q$-calculus defines ordinary differentiation via the limit $\lim_{q \to 1} D_q f(x) = f'(x)$. This limit re-introduces continuum and $0/0$ indeterminacy at the very point where $q$-calculus was supposed to *escape* classical analysis.

ZRC never takes any limit. The parameter $b \ge 2$ is fixed by the regiment; the resolution of the calculus is improved by *increasing the shell index $k$*, not by letting $b$ drift toward $1$. Approximation to classical results is *structural* (finer shells) rather than *analytic* (parameter limits).

**Divergence 3 — Active inter-shell operator $\partial_0$.**

In classical $q$-calculus, the lattice is static — the points $\{q^n\}$ are given once and for all. Moving between lattice levels is just arithmetic. There is no *structure* to the transition.

In ZRC, $\partial_0$ is an explicit graded morphism $\Omega_{\mathcal{R}} \to \Omega_{\mathcal{R}}$ that maps $(x, k) \to (bx, k+1)$. The transition carries not just the value $x \to bx$ but also the *overlay index* $k \to k+1$. Composition of $\partial_0$ gives iterated transitions $\partial_0^m$ with exact geometric scaling, which is the entire content of §3 below.

The consequence: shell advancement in ZRC is a *first-class mathematical object*, not a coordinate change.

**Divergence 4 — Intrinsic non-flat metric coupling.**

Classical $q$-calculus assumes an underlying flat metric (typically Euclidean on $\mathbb{R}$). The $q$-derivative is a scalar operation with no associated geometric obstruction.

ZRC couples directly to non-flat balanced triadic registers $\mathbb{T}^n$ with curvature defect $\Delta$. Whenever a full-capacity triadic register is placed on a shell $S_k$, the Euclidean parallelogram law fails by $S_k(3+3\Delta)$ — an *intrinsic* metric obstruction that classical $q$-calculus does not have. Advancing to shell $k+1$ amplifies this obstruction by exactly $b$ (Theorem 4.1 below).

### 1.3 What the four divergences mean

The four divergences are not independent. Each is a consequence of the same design choice: **remove zero from the substrate and promote it to a boundary operator**. Zero-removal gives Divergences 1 and 2 (no substrate zero, no limit through zero). Zero-promotion gives Divergence 3 ($\partial_0$ as an explicit morphism). And the resulting finite-shell structure forces Divergence 4 (full-capacity registers are finite and hence non-Euclidean).

The four theorems of this module are the operator-theoretic payoff of that single design choice.

---

## 2. $\partial_0$-Shifted Leibniz Algebra

### 2.1 The numerator shift identity (division-free form)

Let $\mathcal{R} = (S_0, b)$ be a Zero-Regiment with $S_0 \ge 1, b \ge 2$. Let $F, G : \mathbb{N} \to \mathbb{Z}$ be shell observables. Recall from the base module:

$$(\sigma F)(k) := F(k + 1), \qquad \delta F(k) := F(k + 1) - F(k)$$

### Theorem 2.1a (Numerator Shift Identity, division-free)

For all shell observables $F, G$ and every boundary $k \in \mathbb{N}$:

$$\delta(F \cdot G)(k) = F(k + 1)\,\delta G(k) + G(k)\,\delta F(k)$$

**Lean 4 declaration:** `leibniz_numerator_shift` (operator module).

**Proof.**

Add and subtract the cross-term $F(k+1) G(k)$:

$$F(k+1) G(k+1) - F(k) G(k) = F(k+1) G(k+1) - F(k+1) G(k) + F(k+1) G(k) - F(k) G(k)$$

Group the first two terms and the last two terms:

$$= F(k+1)\big(G(k+1) - G(k)\big) + G(k)\big(F(k+1) - F(k)\big)$$

$$= F(k+1)\,\delta G(k) + G(k)\,\delta F(k)$$

$\blacksquare$

**Why the statement is worth separating out.** This identity holds *without any hypothesis on $\Delta S_k$ dividing anything*. It is a pure polynomial identity over $\mathbb{Z}$. Every ZRC Leibniz-type theorem follows from this identity plus a division step. The Lean formalization keeps this separation: `leibniz_numerator_shift` is proved as a standalone theorem, and the division-based rule (`regiment_leibniz_product_rule`) is derived from it.

### 2.2 The Leibniz rule (division-based form)

### Theorem 2.1b (Regiment Leibniz Product Rule)

Assume $\Delta S_k \mid \delta F(k)$ and $\Delta S_k \mid \delta G(k)$ (so that both derivatives are defined integrally at $k$). Then:

$$\mathcal{D}_{\mathcal{R}}(F \cdot G)(k) = F(k + 1)\,\mathcal{D}_{\mathcal{R}} G(k) + G(k)\,\mathcal{D}_{\mathcal{R}} F(k)$$

**Lean 4 declaration:** `regiment_leibniz_product_rule` (operator module).

**Proof.**

By Theorem 2.1a, $\delta(F \cdot G)(k) = F(k+1)\,\delta G(k) + G(k)\,\delta F(k)$. Dividing by the strictly positive integer $\Delta S_k \ge 1$ and using the divisibility hypotheses to substitute $\mathcal{D}_{\mathcal{R}} F(k) = \delta F(k) / \Delta S_k$ and $\mathcal{D}_{\mathcal{R}} G(k) = \delta G(k) / \Delta S_k$:

$$\mathcal{D}_{\mathcal{R}}(F \cdot G)(k) = \frac{F(k+1)\,\delta G(k) + G(k)\,\delta F(k)}{\Delta S_k} = F(k+1)\,\mathcal{D}_{\mathcal{R}} G(k) + G(k)\,\mathcal{D}_{\mathcal{R}} F(k)$$

$\blacksquare$

### 2.3 Why the shift $F(k+1)$ matters

The classical continuous Leibniz rule is $(fg)' = f'g + fg'$ — symmetric, no shift. The classical discrete forward-difference Leibniz rule is $\Delta(fg)(k) = f(k+1)\Delta g(k) + g(k)\Delta f(k)$ — shifted.

ZRC inherits the *discrete* form because ZRC's derivative is a forward-difference quotient, not a limit. This is not a defect — it is the correct formula for forward-difference calculus, and it is what makes the summation-by-parts identity (§3) clean.

**Comparison with backward differences.** A backward-difference operator $\nabla F(k) = F(k) - F(k-1)$ would give $\nabla(fg)(k) = f(k)\nabla g(k) + g(k-1)\nabla f(k)$, shifting the *other* term. ZRC uses forward differences throughout, so the shift is consistently on the first factor. This uniformity is what allows summation by parts to telescope cleanly in §3.

**Comparison with continuous Leibniz.** In the limit $b \to 1^+$ (formally), $\mathcal{D}_{\mathcal{R}} F(k) \to F'(x)$ and $F(k+1) - F(k) = \Delta S_k \cdot \mathcal{D}_{\mathcal{R}} F(k) \to 0$, so the shift $F(k+1)$ converges to $F(k)$ and the classical Leibniz rule is recovered. ZRC's rule is the *structural $q = b$* form of classical Leibniz, with the shift surviving at finite scale and vanishing in the (never-taken) continuum limit.

**Consequence for the algebra.** Because the shift is by $\partial_0$ (moving to the next shell), *every product rule in ZRC carries the same shift structure*. This makes the operator algebra self-consistent: $\mathcal{D}_{\mathcal{R}}$, $\sigma$, and $\delta$ together form a three-operator system with uniform shift structure.

---

## 3. Summation by Parts Across Shells

### 3.1 The discrete integration-by-parts identity

The classical discrete summation-by-parts identity says: for any sequence $f_k, g_k$ and any upper bound $n$,

$$\sum_{k=0}^{n-1} f_{k+1} \Delta g_k = \big(f_n g_n - f_0 g_0\big) - \sum_{k=0}^{n-1} g_k \Delta f_k$$

where $\Delta g_k = g_{k+1} - g_k$. This is the discrete analog of integration by parts $\int u \, dv = [uv] - \int v \, du$.

### Theorem 2.2 (Discrete Summation by Parts Across Shells)

For all shell observables $F, G : \mathbb{N} \to \mathbb{Z}$ and every $n \in \mathbb{N}$:

$$\sum_{k=0}^{n-1} F(k + 1)\,\delta G(k) = \big(F(n) G(n) - F(0) G(0)\big) - \sum_{k=0}^{n-1} G(k)\,\delta F(k)$$

**Lean 4 declarations:** `shellSum_forwardDiff_telescoping` (helper), `summation_by_parts_shells` (main).

### 3.2 Proof strategy

The proof is two telescoping steps. First, we need the *telescoping helper*:

$$\sum_{k=0}^{n-1} \delta F(k) = F(n) - F(0)$$

formalized as `shellSum_forwardDiff_telescoping` (a five-line induction: base case $n = 0$ trivial, induction case adds $\delta F(k) = F(k+1) - F(k)$ which cancels the previous $F(k)$).

Then the main theorem follows from Theorem 2.1a: sum the numerator shift identity $\delta(F \cdot G)(k) = F(k+1)\,\delta G(k) + G(k)\,\delta F(k)$ from $k = 0$ to $n - 1$:

$$\sum_{k=0}^{n-1} \delta(F \cdot G)(k) = \sum_{k=0}^{n-1} F(k+1)\,\delta G(k) + \sum_{k=0}^{n-1} G(k)\,\delta F(k)$$

The LHS telescopes (by the helper) to $F(n) G(n) - F(0) G(0)$. Rearranging:

$$\sum_{k=0}^{n-1} F(k+1)\,\delta G(k) = \big(F(n) G(n) - F(0) G(0)\big) - \sum_{k=0}^{n-1} G(k)\,\delta F(k)$$

$\blacksquare$

### 3.3 Why it matters

Summation by parts is the discrete analog of integration by parts. In continuous calculus, it is the primary tool for:

- Proving energy identities (multiply a PDE by a test function, integrate, move derivatives).
- Establishing adjoint operators.
- Bounding error terms in numerical analysis.

In ZRC, summation by parts is what allows **shell-level conserved quantities to be derived from local derivative identities**. If $\mathcal{D}_{\mathcal{R}} F$ and $\mathcal{D}_{\mathcal{R}} G$ satisfy a certain relationship, then the sum over a sequence of shells can be rearranged to exhibit boundary terms plus derivative terms — which is exactly the mechanism behind the *discrete fundamental theorem* and its applications.

**Connection to the base FTC.** The base module's `discrete_ftc_telescoping` is the special case $G = 1$ (constant observable): then $\delta G = 0$ and $\sum F(k+1) \cdot 0 = 0$, giving $\sum \delta F(k) = F(n) - F(0)$. So the base FTC is a *degenerate case* of summation by parts. The operator module's summation-by-parts theorem is the general form, and the base FTC is its rank-one case.

### 3.4 Shell-weighted extension

The base module's shell integral is $\int_m^n f(k)\,d_{\mathcal{R}} S_k = \sum_{k=m}^{n-1} f(k)\,\Delta S_k$. Weighting by $\Delta S_k$, summation by parts becomes:

$$\sum_{k=0}^{n-1} F(k+1)\,\delta G(k)\,\Delta S_k = \big(F(n) G(n) - F(0) G(0)\big) \Delta S_n - \sum_{k=0}^{n-1} G(k)\,\delta F(k)\,\Delta S_k + \text{(boundary correction)}$$

(approximate form; the exact statement in ZRC is the unweighted one, since $\Delta S_k$ varies with $k$ and a direct weighted version needs the shift to carry through the weight).

The unweighted summation-by-parts identity is what the Lean module formalizes. The weighted extension is an area for future work — see §6.4.

---

## 4. Iterated $\partial_0^m$ Shell Transitions and Geometric Capacity Scaling

### 4.1 The $\partial_0^m$ law

The active zero-overlay operator $\partial_0 : \Omega_{\mathcal{R}} \to \Omega_{\mathcal{R}}$ is defined in the base module by $\partial_0(x, k) := (b \cdot x,\; k+1)$. Iterating it gives the $m$-fold composition $\partial_0^m$, defined recursively by $\partial_0^0(\text{st}) = \text{st}$ and $\partial_0^{m+1}(\text{st}) = \partial_0(\partial_0^m(\text{st}))$.

### Theorem 3.1 (Iterated $\partial_0^m$ Properties)

For every state $\text{st} = (x, k) \in \Omega_{\mathcal{R}}$ and every $m \in \mathbb{N}$:

1. **Level advancement:** $\operatorname{level}(\partial_0^m(\text{st})) = k + m$.
2. **Geometric amplification:** $\operatorname{val}(\partial_0^m(\text{st})) = b^m \cdot x \in \mathcal{S}_{k+m}$.
3. **Differential scaling:** $\Delta S_{k+m} = b^m \cdot \Delta S_k$.

**Lean 4 declarations:** `partialZeroIter` (definition), `partialZeroIter_props` (properties 1 and 2), `shellDifferential_shift_scaling` (property 3).

### 4.2 Proof

All three statements are proven by induction on $m$.

**Level advancement (induction).** Base case $m = 0$: $\partial_0^0(\text{st}) = \text{st}$, so level $= k = k + 0$. Induction step: assume level of $\partial_0^m(\text{st})$ is $k + m$; then $\partial_0^{m+1}(\text{st}) = \partial_0(\partial_0^m(\text{st}))$ has level (level of $\partial_0^m(\text{st})$) $+ 1 = (k + m) + 1 = k + (m+1)$.

**Geometric amplification (induction).** Base case $m = 0$: $\text{val}(\partial_0^0(\text{st})) = x = b^0 \cdot x$. Induction step: assume $\text{val}(\partial_0^m(\text{st})) = b^m \cdot x$; then

$$\text{val}(\partial_0^{m+1}(\text{st})) = b \cdot \text{val}(\partial_0^m(\text{st})) = b \cdot (b^m \cdot x) = b^{m+1} \cdot x$$

**Differential scaling.** Since $\Delta S_k = S_k(b - 1)$ and $S_{k+m} = S_0 b^{k+m} = b^m \cdot S_0 b^k = b^m \cdot S_k$, we have

$$\Delta S_{k+m} = S_{k+m}(b - 1) = b^m S_k(b - 1) = b^m \cdot \Delta S_k$$

$\blacksquare$

### 4.3 What iterated $\partial_0$ gives us

**Scale-invariant renormalization.** In classical renormalization group (RG) flow, a scale parameter $\mu$ runs continuously: $d\mu / d\log t = \beta(\mu)$. In ZRC, "running to scale $k + m$" is the discrete iteration $\partial_0^m$, and its effect on the shell differential is *exactly multiplicative* by $b^m$. This is the discrete RG flow: no $\beta$-function, no fixed points, no anomalous dimensions — just $b^m$ scaling across every observable.

**Consequence for shell-level asymptotics.** Any observable that is a polynomial or exponential function of $S_k$ transforms predictably across $m$ shell transitions. If $F(k) = f(S_k)$, then $F(k+m) = f(b^m S_k)$ — which for the observables of interest (like the quadratic $S_k^2$) is an *exact* scaling.

**Connection to the base FTC.** The base FTC says $\int_0^n \mathcal{D}_{\mathcal{R}} F \, d_{\mathcal{R}} S_k = F(n) - F(0)$. Using iterated $\partial_0$, we can interpret $\int_0^n$ as $\int_0^n$ over shells reached by $\partial_0^n$ from shell $0$. The "endpoint" is $\partial_0^n(\text{st}_0)$'s value; the FTC says the shell integral of $\mathcal{D}_{\mathcal{R}} F$ between shells $0$ and $n$ equals $F$ evaluated on $\partial_0^n(\text{st}_0)$ minus $F$ on $\text{st}_0$. This is the geometric interpretation of the FTC: **integration by parts along the $\partial_0$ orbit**.

### 4.4 Consequence: exact shell-level combinatorics

Iterated $\partial_0$ interacts with the combinatorial theorems of §4 to give *closed-form shell-level computations*. For example, the geometric shell series of the combinatorics module:

$$(b - 1) \sum_{k=0}^{n-1} S_k = S_n - S_0$$

can be read as: the cumulative (b-1)-weighted shell capacity up to $n-1$ equals the shell-capacity span from $0$ to $n$. This is the discrete analog of $\int_1^b x^{-1} dx = \log b$: a cumulative sum equals a difference of boundary values. In ZRC, this identity is available *without* logarithms and *without* integration over a continuum — it is an exact integer identity by induction.

---

## 5. Shell-Coupled Triadic Curvature Divergence

### 5.1 Setup

The base module establishes the triadic parallelogram defect:

$$\mathcal{E}_{\text{Euclid}}(n, \Delta) = \big(2\|u\|_\Delta^2 + 2\|v\|_\Delta^2\big) - \big(\|u \oplus v\|_\Delta^2 + \|u \ominus v\|_\Delta^2\big) = n(3 + 3\Delta)$$

where $u = v = (+1, \dots, +1) \in \mathbb{T}^n$. This is the *metric obstruction to flat geometry*: nonzero for $\Delta \ne -1$, linear in $n$.

The operator theory question is: **what happens to this obstruction when we advance the shell**? If shell $S_k$ hosts a full-capacity register $\mathbb{T}^{S_k}$, then the discrepancy is $S_k(3 + 3\Delta)$ on shell $k$. Advancing to shell $k+1$ via $\partial_0$ changes the shell ceiling from $S_k$ to $S_{k+1} = b S_k$ — and hence changes the discrepancy.

### Theorem 4.1 (Shell-Coupled Exponential Discrepancy Amplification)

For every regiment $\mathcal{R} = (S_0, b)$ and every $k \in \mathbb{N}$ and $\Delta \in \mathbb{Z}$:

$$\mathcal{E}_{\text{Euclid}}(S_{k+1}, \Delta) = b \cdot \mathcal{E}_{\text{Euclid}}(S_k, \Delta)$$

**Lean 4 declarations:** `shell_coupled_triadic_discrepancy` (the identity on shell $k$), `shell_triadic_discrepancy_amplification` (the amplification statement).

### 5.2 Proof

Direct computation using $S_{k+1} = b S_k$ and the base discrepancy formula $\mathcal{E}_{\text{Euclid}}(n, \Delta) = n(3 + 3\Delta)$:

$$\mathcal{E}_{\text{Euclid}}(S_{k+1}, \Delta) = S_{k+1}(3 + 3\Delta) = b S_k(3 + 3\Delta) = b \cdot \mathcal{E}_{\text{Euclid}}(S_k, \Delta)$$

$\blacksquare$

### 5.3 Why amplification matters

**Geometric interpretation.** The Euclidean metric discrepancy *grows geometrically with shell advancement*. If you start at shell $k_0$ with discrepancy $D_0$, then after $m$ shell transitions the discrepancy is $b^m D_0$. This is not a *small perturbation* that can be absorbed into a "flat approximation" — it is a *geometrically growing obstruction* that no flat projection can hide at large shell.

**Twin of anti-fragmentation.** This is the geometric twin of the valuation conservation theorem from the base paper. There, valuation depth $v_p(x)$ grows logarithmically in $x$, and exceeding $\log_2 S_k$ forces a shell transition. Here, metric obstruction grows *linearly in shell ceiling* and *geometrically under shell advancement*. Both are cases where flat geometry (for valuation: infinite prime fragmentation; for triadic: Euclidean inner products) *fails at scale* — and both failures are quantified in exact integer formulas.

**Consequence for local-to-global pipelines.** Any pipeline that tries to glue triadic (or any non-flat) data across shells using a flat geometric stage must either:

- (a) Operate entirely within one shell and accept the discrepancy $S_k(3+3\Delta)$ at that shell.
- (b) Re-embed at each shell, paying a fresh discrepancy at every level.

There is no third option: the amplification theorem shows that *no* flat embedding works across shells without geometric growth of error.

### 5.4 Structural significance

The two theorems `shell_coupled_triadic_discrepancy` and `shell_triadic_discrepancy_amplification` make explicit what the base module's non-embeddability theorem only hints at: **non-embeddability is not a static property of one register; it is a *scaling phenomenon*.** The discrepancy at shell $k$ is one number; the discrepancy at shell $k+1$ is $b$ times that number; and the *sequence* of discrepancies across shells is a geometric progression.

This is a new kind of obstruction — classically, obstructions to embedding are *per-object* (e.g., whether a manifold embeds in $\mathbb{R}^n$ is a yes/no per manifold). In ZRC, the obstruction is *per-shell* and scales across the shell hierarchy. The amplification theorem makes this an exact structural property.

---

## 6. Where This Goes

### 6.1 Immediate consequences

- **Every operator theorem in the base module is a special case** of a corresponding theorem in this module (with $\Delta S_k$ set to 1, the classical discrete calculus emerges).
- **Iterated $\partial_0^m$ gives ZRC a "differentiation by shell" paradigm**: any function can be sampled at shells $k, k+1, k+2, \dots$ and the derivative is the normalized difference. This is exactly the constructive analog of taking a continuum limit — but with no limit, no completeness axiom, no external parameter.
- **Shell-coupled divergence** connects the *geometric* obstruction (parallelogram discrepancy) to the *scale* structure (shell advancement), giving the first quantitative bridge between ZRC's calculus and its geometry.

### 6.2 Open questions

- **Weighted summation by parts.** The current summation-by-parts identity is unweighted. The shell-weighted version (with $\Delta S_k$ factors) is a natural extension — its formalization would give the full discrete integration-by-parts identity for shell integrals.
- **Higher-order $\partial_0$ derivatives.** The base module defines the first derivative $\mathcal{D}_{\mathcal{R}} F(k) = \delta F(k)/\Delta S_k$. Higher derivatives like $\mathcal{D}_{\mathcal{R}}^2 F(k)$ would involve the second-order differences and their scaling. This is not yet formalized.
- **Shell-coupled partial derivatives.** For multi-variable shell observables (e.g., a function on $\mathcal{S}_k \times \mathcal{S}_\ell$), partial derivatives with respect to each shell would give a multivariable ZRC. This is the natural next module.

### 6.3 Interaction with the combinatorics module

The three theorems of the combinatorics module (`cumulative_ceiling_closed_form`, `cumulative_differential_equals_ceiling_span`, `quadratic_ceiling_derivative_identity`) complement the operator theory: the operator module gives the *algebraic* laws (how derivatives compose), the combinatorics module gives the *closed-form evaluations* (what specific derivatives of specific functions look like). Together they give a complete picture of the "algebra of shell observables".

### 6.4 Placement relative to classical discrete calculus

Classical discrete calculus (finite differences, summation by parts, Faulhaber's formulas) is the special case $\Delta S_k = 1$ for all $k$, i.e., $b \to 1$ with $S_0 \to \infty$ in a specific limit. ZRC operator theory generalizes it to arbitrary positive $\Delta S_k$. But the *generalization is not just an arbitrary reweighting*: the shell differentials $\Delta S_k = S_k(b-1)$ are geometrically structured — they grow exponentially with $k$, and this growth has consequences.

**The exact weighting matters.** If you generalize classical discrete calculus to arbitrary $\Delta S_k$ (just replace every 1 with $\Delta S_k$), you get *one* algebra. ZRC's operator theory is the *specific* generalization where $\Delta S_k = S_k(b-1)$. This specialization is what gives the shell-coupled divergence amplification theorem: without the geometric structure of $\Delta S_k$, there would be no $b^m$ scaling law and no quantitative obstruction to flat geometry.

---

## 7. Summary Table

| Theorem | Formal statement | Lean 4 declaration | Significance |
| :--- | :--- | :--- | :--- |
| 2.1a | $\delta(FG)(k) = F(k+1)\delta G(k) + G(k)\delta F(k)$ | `leibniz_numerator_shift` | Division-free Leibniz identity |
| 2.1b | $\mathcal{D}_{\mathcal{R}}(FG)(k) = F(k+1)\mathcal{D}_{\mathcal{R}} G(k) + G(k)\mathcal{D}_{\mathcal{R}} F(k)$ | `regiment_leibniz_product_rule` | Leibniz for $\mathcal{D}_{\mathcal{R}}$ with shift |
| 2.2 | $\sum_{k<n} F(k+1)\delta G(k) = [FG]_0^n - \sum_{k<n} G(k)\delta F(k)$ | `summation_by_parts_shells` | Discrete integration by parts |
| 3.1a | $\operatorname{level}(\partial_0^m(\text{st})) = k + m$ | `partialZeroIter_props` | Iterated $\partial_0$ level law |
| 3.1b | $\operatorname{val}(\partial_0^m(\text{st})) = b^m x$ | `partialZeroIter_props` | Iterated $\partial_0$ amplification |
| 3.1c | $\Delta S_{k+m} = b^m \Delta S_k$ | `shellDifferential_shift_scaling` | Differential scaling |
| 4.1a | $\mathcal{E}(S_k, \Delta) = S_k(3+3\Delta)$ | `shell_coupled_triadic_discrepancy` | Shell-level discrepancy |
| 4.1b | $\mathcal{E}(S_{k+1}, \Delta) = b \mathcal{E}(S_k, \Delta)$ | `shell_triadic_discrepancy_amplification` | Geometric amplification |

---

## 8. Closing Remarks

The operator theory of ZRC is the algebraic structure that makes the calculus *compose*. Every product rule, every summation-by-parts, every iterated transition, every shell-coupled divergence — all of it is available *constructively over $\mathbb{N}$*, without division (except where explicitly stated), without limits, and without external constants.

The four divergences from classical $q$-calculus (§1) are structural, not cosmetic. They arise from the same design choice — zero-free substrate, active zero-operator — and they propagate through every theorem: the Leibniz shift, the summation-by-parts form, the iterated $\partial_0$ amplification, and the shell-coupled discrepancy amplification are all *specific* to ZRC and have no exact classical analog.

The payoff is *compositional strength*: ZRC's calculus is not just "another way to define derivatives" — it is a *calculus that composes*, with an operator algebra whose laws are exact over $\mathbb{N}$ and whose geometric obstructions scale *exactly* with the shell structure.
