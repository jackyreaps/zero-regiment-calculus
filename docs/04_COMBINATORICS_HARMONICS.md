# 04. Zero-Regiment Combinatorics and Harmonics: Geometric Shell Sums, Cumulative Capacity Laws, and Power Observables

**Author:** James Dean (JackyReaps) (`X-files` Foundational Mathematics & Physics Sector)  
**Date:** December 2026  
**Foundation Reference:** *Zero-Regiment Calculus* ([DOI: 10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436))  
**Lean 4 Verification:** [`../ZeroRegimentCombinatorics.lean`](../ZeroRegimentCombinatorics.lean) (`leanprover/lean4:v4.14.0` core, `sorry`-free)

---

## Preamble

This module handles the *counting* and *harmonic* structure of the shell ladder. It answers three questions:

1. **What is the total ceiling capacity of the first $n$ shells?** A closed-form integer identity (§1): $(b-1) \sum_{k<n} S_k = S_n - S_0$. Proved entirely in $\mathbb{N}$ — no rational division, no zero denominator.

2. **What is the cumulative differential span across the first $n$ boundaries?** Telescoping (§2): $\sum_{k<n} \Delta S_k = S_n - S_0$. This is the shell-ladder analogue of the classical identity that the total span of an interval is the sum of its subintervals.

3. **What is the regiment derivative of a power observable $S_k^p$?** A polynomial harmonic (§3): $\mathcal{D}_{\mathcal{R}}(S_k^2) = S_k(b+1)$ and more generally $\mathcal{D}_{\mathcal{R}}(S_k^p) = S_k^{p-1}\sum_{j=0}^{p-1} b^j$. The factor $[p]_b := \sum_{j=0}^{p-1} b^j$ is the *$q$-integer* at $q = b$ — the shell-ladder analogue of the classical factor $p$ in $\frac{d}{dx}(x^p) = p x^{p-1}$.

Each section shows why the result is constructive (integer arithmetic, explicit witnesses, no limits) and how it differs from classical combinatorics and q-calculus.

---

## 1. Closed-Form Cumulative Ceiling Sums

### 1.1 Setup

Let $\mathcal{R} = (S_0, b)$ be a Zero-Regiment ($S_0 \ge 1, b \ge 2$) with shell ceilings $S_k = S_0 b^k$. Define the **cumulative ceiling sum** over the first $n$ shells ($0 \le k \le n-1$):
$$\Sigma_S(n) := \sum_{k=0}^{n-1} S_k.$$

### 1.2 Theorem 1.1 — Exact Integer Geometric Series

**Theorem** (`cumulative_ceiling_closed_form`). For every Zero-Regiment $\mathcal{R} = (S_0, b)$ and every $n \in \mathbb{N}$:
$$(b - 1)\sum_{k=0}^{n-1} S_k = S_n - S_0 = S_0(b^n - 1).$$

*Proof.* By induction on $n$. For $n = 0$, $\Sigma_S(0) = 0$ and $S_0 - S_0 = 0$. For the successor step, assume the identity holds for $n$:
$$(b-1)\sum_{k=0}^{n-1} S_k = S_n - S_0.$$
Adding $(b-1) S_n$ to both sides and recognizing $(b-1) S_n = S_n(b-1) = \Delta S_n = S_{n+1} - S_n$:
$$(b-1)\left(\sum_{k=0}^{n-1} S_k + S_n\right) = (S_n - S_0) + (S_{n+1} - S_n) = S_{n+1} - S_0.$$
The left side is $(b-1)\Sigma_S(n+1)$, and the right side is $S_{n+1} - S_0$. So the identity holds for $n+1$. By induction, it holds for all $n$. $\blacksquare$

### 1.3 Why this is constructive

The standard geometric series identity
$$\sum_{k=0}^{n-1} r^k = \frac{r^n - 1}{r - 1}$$
requires rational arithmetic: the denominator $r - 1$ must be checked non-zero, and the result is rational (even when the sum is integer, the intermediate expression involves fractions). In ZRC, the identity is **proved in $\mathbb{N}$ only** by *multiplying through by $(b-1)$*:
$$(b - 1) \sum_{k=0}^{n-1} S_k = S_n - S_0.$$
Both sides are integer-valued. No division by $(b-1)$ occurs in the proof. The integer $b \ge 2$ guarantees $b - 1 \ge 1$, so the multiplication is by a positive integer. This is the constructive form: an identity *about integers*, stated entirely in integer terms.

### 1.4 Interpretation

The cumulative capacity of shells $0$ through $n-1$ is *proportional to the final shell's ceiling minus the initial*. This is exactly the geometric series intuition — the sum is dominated by the last term — but expressed as an integer identity rather than a rational expression. In ZRC's calculus (§3 of the base paper), this is the *shell integral* of the constant observable $f(k) = 1 / (b - 1)$ at the ceiling-differential weighting:
$$\int_0^n \frac{1}{b-1} \, d_{\mathcal{R}}S_k = \frac{1}{b-1} \sum_{k=0}^{n-1} \Delta S_k = \frac{S_n - S_0}{b-1},$$
which rearranges to the theorem statement. So the cumulative sum identity is the shell integral of the (constant) reciprocal-weighted observable — a harmony between the combinatorics and the calculus.

**Lean 4 witness.** `cumulative_ceiling_closed_form`.

---

## 2. Cumulative Differential Capacity Conservation

### 2.1 Theorem 2.1 — Cumulative Differential Span

Define the **cumulative differential capacity** across the first $n$ boundaries:
$$\Sigma_{\Delta S}(n) := \sum_{k=0}^{n-1} \Delta S_k.$$

**Theorem** (`cumulative_differential_equals_ceiling_span`). For every Zero-Regiment $\mathcal{R} = (S_0, b)$ and every $n \in \mathbb{N}$:
$$\sum_{k=0}^{n-1} \Delta S_k = S_n - S_0 = S_0(b^n - 1).$$

*Proof.* Direct telescoping. Recall $\Delta S_k := S_{k+1} - S_k$. Then
$$\sum_{k=0}^{n-1} \Delta S_k = \sum_{k=0}^{n-1}(S_{k+1} - S_k) = (S_1 - S_0) + (S_2 - S_1) + \cdots + (S_n - S_{n-1}).$$
The intermediate terms cancel in pairs: $S_1$ appears with a $+$, then a $-$; $S_2$ appears with a $+$ in the second term and a $-$ in the third; and so on. The only surviving terms are $-S_0$ and $+S_n$. Thus $\sum \Delta S_k = S_n - S_0$. Substituting $S_k = S_0 b^k$ gives $S_n - S_0 = S_0(b^n - 1)$. $\blacksquare$

### 2.2 Relationship to Theorem 1.1

The two theorems are *equivalent* in content: both compute $\sum \Delta S_k$ telescopically, but Theorem 1.1 arrives at the same sum via the geometric-series identity for $\sum S_k$, and Theorem 2.1 arrives directly via telescoping of $\Delta S_k$. The two formulations show a hidden duality: the *sum of ceilings* and the *sum of differentials* are both equal (up to a factor $b-1$ on the ceilings side) to the *net span* $S_n - S_0$.

**Why this matters.** In classical calculus, the fundamental theorem states $\int_a^b f'(x) dx = f(b) - f(a)$. Theorem 2.1 is the shell-ladder instance with $f(k) = S_k$: the "derivative" is $\Delta S_k$ (not normalized by $\Delta S_k$, but $\Delta S_k$ itself — because the observable is the ceiling, its difference *is* the differential). The theorem makes the telescoping identity explicit and machine-checked.

**Lean 4 witness.** `cumulative_differential_equals_ceiling_span`.

---

## 3. Exact Regiment Derivatives of Power Observables

### 3.1 Quadratic Shell Derivative

**Theorem 3.1 (Quadratic case)** (`quadratic_ceiling_derivative_identity`). For $F(k) := S_k^2$ and every $k \in \mathbb{N}$:
$$\mathcal{D}_{\mathcal{R}}(S_k^2)(k) = \frac{S_{k+1}^2 - S_k^2}{\Delta S_k} = S_k(b + 1).$$

*Proof.* Substituting $S_{k+1} = b S_k$ and $\Delta S_k = S_k(b-1)$:
$$\frac{S_{k+1}^2 - S_k^2}{\Delta S_k} = \frac{b^2 S_k^2 - S_k^2}{S_k(b-1)} = \frac{S_k^2 (b^2 - 1)}{S_k (b-1)}.$$
Factoring $b^2 - 1 = (b-1)(b+1)$ and cancelling the common $(b-1)$ (which is positive since $b \ge 2$) and the common $S_k$:
$$\frac{S_k^2 (b-1)(b+1)}{S_k (b-1)} = S_k(b+1). \quad \blacksquare$$

**Interpretation.** In classical calculus, $\frac{d}{dx}(x^2) = 2x$. In ZRC, $\mathcal{D}_{\mathcal{R}}(S_k^2) = S_k(b+1)$. The classical factor $2$ is replaced by the *$q$-integer* $[2]_b := b + 1$. When $b \to 1$ (formally — ZRC does not take this limit), $[2]_b \to 2$ and the classical rule is recovered. At $b = 2$, $[2]_2 = 3$, so $\mathcal{D}_{\mathcal{R}}(S_k^2) = 3 S_k$ — a threefold scaling rather than classical double.

### 3.2 General Power Rule

**Theorem 3.2 (General power form)** (documented in the base paper §3.3(2), formalized for $p = 2$ in Lean). For every $p \ge 1$ and every $k \in \mathbb{N}$:
$$\mathcal{D}_{\mathcal{R}}(S_k^p)(k) = S_k^{p-1} \sum_{j=0}^{p-1} b^j = S_k^{p-1} \cdot [p]_b.$$

*Proof.* Substituting $S_{k+1} = b S_k$:
$$\mathcal{D}_{\mathcal{R}}(S_k^p)(k) = \frac{(b S_k)^p - S_k^p}{S_k(b-1)} = \frac{S_k^p (b^p - 1)}{S_k (b-1)}.$$
Factoring $b^p - 1 = (b-1)\sum_{j=0}^{p-1} b^j$ (the standard geometric sum identity — proved in $\mathbb{N}$ as in Theorem 1.1) and cancelling:
$$= S_k^{p-1} \sum_{j=0}^{p-1} b^j. \quad \blacksquare$$

### 3.3 What this gives combinatorics

The factor $[p]_b = \sum_{j=0}^{p-1} b^j$ is *the $q$-integer at $q = b$*. In classical $q$-calculus, $[p]_q$ is a formal expression involving the parameter $q$; in ZRC, $[p]_b$ is an exact integer (since $b \ge 2$ is an integer) with a closed form. This makes the power rule *integer-exact* — no fractions, no limits, no continuity.

The $q$-deformation is not just a formal calculus exercise: it gives a canonical integer coefficient for every power observable, and the coefficient $[p]_b$ has a clear combinatorial interpretation (the number of ways to "choose from" $p$ shell levels, with $b$ options per level — an interpretation that parallels how $\binom{p}{k}$ counts choices without ordering).

**Lean 4 witnesses.** `quadratic_ceiling_derivative_identity` (the $p = 2$ case is formalized explicitly). The $p \ge 3$ cases are one-line extensions via the geometric-sum identity already used in Theorem 1.1; the base paper §3.3(2) states the general form and notes the geometric-sum step.

---

## 4. What This Module Adds to Mathematics

### 4.1 To combinatorics

The ZRC combinatorics module is a small but structurally complete set of *integer-only* identities on geometric shell ladders. It does not replace classical combinatorics — it *complements* it by providing integer-exact versions of identities that classical combinatorics states in rational terms. This is particularly relevant for applications in *computability* and *formal verification*, where integer-only statements are easier to type-check without continuous-arithmetic extensions.

The closed-form identity $(b-1)\sum S_k = S_n - S_0$ is a case study: its classical version $\sum r^k = (r^n - 1)/(r-1)$ is not directly typeable in $\mathbb{N}$ (division would need to be checked for well-definedness), whereas the ZRC version is stated entirely in $\mathbb{N}$ and typechecks by induction. This is the constructive claim in miniature.

### 4.2 To $q$-calculus

The power rule $\mathcal{D}_{\mathcal{R}}(S_k^p) = S_k^{p-1}[p]_b$ recovers the classical q-calculus formula $D_q(x^p) = [p]_q x^{p-1}$ — but in ZRC, $[p]_b$ is an integer and $b \ge 2$ is a fixed structural parameter (not a formal one). This *sharpens* the q-calculus identity: in classical q-calculus, the formula is a formal identity about rational functions in $q$ and $x$; in ZRC, it is an integer identity about shell observables.

The interpretation of $[p]_b$ as a combinatorial count (choosing from $p$ shell levels with $b$ options each) is a *conceptual addition* to the q-calculus literature — where the $q$-integer is usually treated as an algebraic object, not a combinatorics.

### 4.3 To the base calculus

The combinatorics module completes the base calculus in a specific way. The base paper's Theorem 3.3(2) states the power rule; the combinatorics module provides the exact integer-only proof and the closed-form coefficient $[p]_b$. The base paper's Theorem 3.1 provides the shell refinement; the combinatorics module provides the cumulative span identities that show *how* shells compose.

Together with the operator theory (`docs/02`) and metric geometry (`docs/03`), the combinatorics module completes the four-element structure of ZRC: **substrate** (base), **operators** (`docs/02`), **metrics** (`docs/03`), and **combinatorics** (`docs/04`). Each builds on the base module; none requires external libraries.

---

## 5. Verification Map

| Paper § | Theorem | Lean 4 declaration |
|---|---|---|
| §1.1 | Geometric shell series | `cumulative_ceiling_closed_form` |
| §2.1 | Cumulative differential span | `cumulative_differential_equals_ceiling_span` |
| §3.1 | Quadratic shell derivative | `quadratic_ceiling_derivative_identity` |
