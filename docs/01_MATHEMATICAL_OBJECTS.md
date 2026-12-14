# 01. Master Reference of Mathematical Objects, Operators, Derivatives, and Invariants

**Author:** James Dean (JackyReaps) (`X-files` Foundational Mathematics & Physics Sector)  
**Date:** December 2026  
**Archive DOI:** [10.5281/zenodo.25203436](https://doi.org/10.5281/zenodo.25203436)  
**Verified Toolchain:** `leanprover/lean4:v4.14.0` (Zero Mathlib dependencies, `sorry`-free)

---

## 0. Purpose and Scope

This document is the **master reference index** for the Zero-Regiment Calculus (ZRC) sector. It enumerates every primitive object, operator, derivative, integral, invariant, and obstruction that appears anywhere in the four Lean 4 modules and three companion documentation files. Its function is threefold:

1. **Single source of truth** — any symbol or definition used in the sector is defined here with its Lean declaration name so that papers, docs, and code stay synchronized.
2. **Cross-reference map** — every entry points to the theorem or file where it is proved or used, so a reader can navigate from "the object" to "the theorems about it" without searching.
3. **Narrative anchor** — each section carries a short prose explanation of *why* the object exists and *what classical mathematics it replaces or extends*. This is not a theorem list; it is a story of design choices with rationale.

The intended reading order for a newcomer:

1. This document (§1–§5) to fix the vocabulary.
2. The base paper `ZeroRegimentCalculus.md` (§2–§5) for the core calculus.
3. The three expanded docs (`02_OPERATOR_THEORY.md`, `03_METRIC_GEOMETRY.md`, `04_COMBINATORICS_HARMONICS.md`) for the extensions.

The intended reading order for a returning reader who needs a specific result: skip to §3 (operators), §4 (anti-fragmentation), §5 (triadic geometry), or §6 (combinatorics) directly.

---

## 1. Library Architecture

ZRC is organized into four coupled Lean 4 modules, each formalizing one stratum of the theory. Every module depends only on Lean 4 core — no Mathlib, no external libraries, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

| Order | Documentation File | Lean 4 Module | Core Mathematical Domain |
| :--- | :--- | :--- | :--- |
| **01** | [`01_MATHEMATICAL_OBJECTS.md`](01_MATHEMATICAL_OBJECTS.md) | *All Modules* | Master reference of every object, operator, derivative, and invariant |
| **02** | [`02_OPERATOR_THEORY.md`](02_OPERATOR_THEORY.md) | [`../ZeroRegimentOperatorTheory.lean`](../ZeroRegimentOperatorTheory.lean) | ∂₀-shifted Leibniz algebra, summation by parts, iterated ∂₀, shell-coupled divergence |
| **03** | [`03_METRIC_GEOMETRY.md`](03_METRIC_GEOMETRY.md) | [`../ZeroRegimentMetricGeometry.lean`](../ZeroRegimentMetricGeometry.lean) | Polarization residual, non-additivity defect laws, non-embeddability, ultrametric gluing slack |
| **04** | [`04_COMBINATORICS_HARMONICS.md`](04_COMBINATORICS_HARMONICS.md) | [`../ZeroRegimentCombinatorics.lean`](../ZeroRegimentCombinatorics.lean) | Closed-form geometric shell sums, cumulative differential span, quadratic derivatives |

The **base module** `ZeroRegimentCalculus.lean` sits underneath all three extension modules and is documented in the base paper `ZeroRegimentCalculus.md`, not in this docs/ tree. The three extension modules all `import ZeroRegimentCalculus` and reuse its primitives — `ZeroRegiment`, `OverlayState`, `partialZero`, `shellCeiling`, `shellDifferential`, `regimentDerivative`, `Trit`, `registerCurvedNormSq`, and the base theorems — without redefinition.

### Why four modules and not one

The Lean 4 core is deliberately lean. Everything in the ZRC sector *could* be a single file, but splitting into four modules keeps the dependency graph acyclic and readable:

- **Base module** — zero-free shells, `∂₀`, the calculus of `𝒟_ℛ`, and the triadic norm with its parallelogram defect. This is the "what is ZRC" file.
- **Operator module** — the algebraic machinery on top of `𝒟_ℛ` (Leibniz, summation by parts, iteration). This is the "how does the calculus compose" file.
- **Metric module** — the geometric invariants and obstructions of `𝕋ⁿ`. This is the "what does geometry look like" file.
- **Combinatorics module** — closed-form identities for sums over shells and derivatives of powers. This is the "what can we compute exactly" file.

Each extension module can be independently inspected by a reader who only cares about that stratum. A reader who only wants the summation-by-parts identity opens `ZeroRegimentOperatorTheory.lean`, not all four files.

---

## 2. Foundational Objects and Graded State Spaces

### 2.1 Zero-Free Finite-Scale Shell ($\mathcal{S}(S)$ / `FiniteScaleShell`)

**Definition.** For any positive integer ceiling $S \ge 1$,

$$\mathcal{S}(S) := \{ x \in \mathbb{N} \mid 1 \le x \le S \}$$

**Structural role.** The shell is the atomic unit of ZRC. It exists to exclude zero *by construction*: $0 \notin \mathcal{S}(S)$ for all $S \ge 1$. Every shell state has an **atomic floor** $1$ and a **structural ceiling** $S$.

**Why this matters.** Classical mathematics places $0$ inside every number system — inside $\mathbb{N}$, inside $\mathbb{Z}$, inside every ring, field, and Banach space. This placement is convenient for linear algebra but creates two pervasive pathologies:

1. **Multiplicative annihilation** — $0 \cdot x = 0$ erases structural history whenever a projection collapses a state to zero, which is exactly what happens when a valuation projection collapses modulo $p^W$ (the classical substrate-zero pathology, now formalized as `witt_truncation_quotient_collapse`).
2. **Division singularities** — every rate-of-change definition imports $0/0$ at scale boundaries, requiring $\varepsilon$–$\delta$ limits, distributions, or renormalization to patch.

Removing zero from the substrate and promoting it to a *boundary operator* (see §2.3) eliminates both pathologies at the root. Nothing in ZRC can be annihilated by zero, because zero is not a state — it is the transition between states.

**Lean declaration.** `FiniteScaleShell` (from the base module).

### 2.2 Zero-Regiment ($\mathcal{R} = (S_0, b)$ / `ZeroRegiment`)

**Definition.** A **regiment** is an ordered pair $(S_0, b) \in \mathbb{N} \times \mathbb{N}$ with initial unit ceiling $S_0 \ge 1$ and integer amplification base $b \ge 2$. It generates the nested shell hierarchy

$$S_k := S_0 \cdot b^k, \qquad \mathcal{S}_k := \mathcal{S}(S_k), \qquad \mathcal{S}_0 \subsetneq \mathcal{S}_1 \subsetneq \mathcal{S}_2 \subsetneq \cdots$$

and the inter-shell ceiling differentials

$$\Delta S_k := S_{k+1} - S_k = S_k(b - 1)$$

**Structural role.** The regiment is the *temporal* (or *scale*) structure of ZRC. It says: how do we move from one shell to the next? The answer is: multiply the ceiling by $b$ and take the difference. Every derivative in ZRC divides by a $\Delta S_k$, and every $\Delta S_k \ge S_k \ge 1$ is strictly positive by the regiment axioms — which is why *the regiment derivative is total*: there is no boundary where it is undefined.

**Why this matters.** Classical Jackson $q$-calculus operates on an unbounded zero-inclusive field (typically $\mathbb{R}$ or $\mathbb{C}$) with geometric lattices $\{q^n : n \in \mathbb{Z}\} \cup \{0\}$, and defines ordinary differentiation via the limit $\lim_{q \to 1} D_q f(x) = f'(x)$. This limit **re-imports** the continuum and $0/0$ indeterminacy that $q$-calculus was supposed to be an alternative to.

ZRC differs in three specific ways:

- **$b \ge 2$ is fixed**, not a parameter approaching $1$. There is no continuum limit in ZRC. The approximation to classical calculus is *structural*, achieved by increasing $k$ (finer shells) rather than by letting a parameter drift.
- **Every state is integer-valued**, not field-valued. $\mathcal{D}_{\mathcal{R}}$ maps integer observables to integer derivatives whenever the division is exact, which happens structurally for scale-linear, quadratic, and polynomial observables (§3.3).
- **The shell ceiling is finite**, not an infinite lattice. Any asymptotics is relative to the specific shell $k$, not to a completed infinite space.

**Lean declaration.** `ZeroRegiment` (base module).

### 2.3 Overlay State Space ($\Omega_{\mathcal{R}}$ / `OverlayState`) and Active Zero-Overlay Operator ($\partial_0$)

**Definition.** The overlay state space is the fibered domain

$$\Omega_{\mathcal{R}} := \bigsqcup_{k=0}^{\infty} \big( \mathcal{S}_k \times \{k\} \big) = \{ (x, k) \in \mathbb{N} \times \mathbb{N} \mid 1 \le x \le S_0 b^k \}$$

The **active zero-overlay operator** is

$$\partial_0 : \Omega_{\mathcal{R}} \to \Omega_{\mathcal{R}}, \qquad \partial_0(x, k) := (b \cdot x,\; k + 1)$$

**Structural role.** Here is the conceptual inversion at the heart of ZRC. Zero is not an element of the substrate — but zero is also not deleted. It is *re-instantiated* as the boundary transition between shells. The transition $\partial_0$ is:

- **Total**: defined on every state $\Omega_{\mathcal{R}}$.
- **Injective**: $bx_1 = bx_2 \Rightarrow x_1 = x_2$, formalized as `partialZero_injective` in the base module.
- **Geometrically uniform**: it dilates by the factor $b$ on every shell.
- **Zero-collapse-free**: it can never map any state to zero, because every target is in the next shell which is again zero-free.

Iterating $\partial_0$ $m$ times gives

$$\partial_0^m(x, k) = (b^m \cdot x,\; k + m), \qquad \Delta S_{k+m} = b^m \cdot \Delta S_k$$

and both properties are formalized as `partialZeroIter_props` and `shellDifferential_shift_scaling` in `ZeroRegimentOperatorTheory.lean`.

**Why this matters.** This is the *constructive* replacement for the concept of "moving to a finer scale" that appears everywhere in classical analysis. In classical calculus, taking a limit $\Delta x \to 0$ is an external operation on the completed real line. In ZRC, "moving to a finer scale" is *the iteration of $\partial_0$* — an internal integer operation that increases the shell index by 1 and multiplies the ceiling by $b$. No external parameter, no limit, no completeness.

The m-fold iteration theorem has an exact arithmetic consequence: **the differential capacity of shell $k$ after $m$ transitions equals $b^m$ times the capacity of shell $k$**. This is the discrete geometric-scaling law that replaces classical renormalization group flow: instead of continuous scale running $d\mu/dt = -\gamma\mu$, ZRC has discrete exponential scale $S_{k+1} = b \cdot S_k$, and everything scales with $b$ exactly.

**Lean declarations.** `OverlayState` (base), `ZeroRegiment.partialZero` (base), `partialZeroIter` (operator module), `partialZeroIter_props` (operator module).

---

## 3. Regiment Differential and Integral Calculus

### 3.1 Forward Shift and Numerator Difference

**Definition.** For any shell observable $F : \mathbb{N} \to \mathbb{Z}$ and boundary $k \in \mathbb{N}$:

$$(\sigma F)(k) := F(k + 1), \qquad \delta F(k) := F(k + 1) - F(k)$$

**Structural role.** These are the atomic operators on shell observables. $\sigma$ shifts the shell index; $\delta$ measures the boundary change. Everything else in ZRC's calculus is built from these two.

**Lean declarations.** `sigmaShift`, `deltaForward` (operator module).

### 3.2 Regiment Proportional Derivative ($\mathcal{D}_{\mathcal{R}}$ / `regimentDerivative`)

**Definition.** At overlay boundary $k \in \mathbb{N}$, the regiment proportional derivative is

$$\mathcal{D}_{\mathcal{R}} F(k) := \frac{F(k + 1) - F(k)}{\Delta S_k} = \frac{\delta F(k)}{S_k (b - 1)}$$

**Structural role.** $\mathcal{D}_{\mathcal{R}}$ is the ZRC replacement for the classical derivative. It is *total* because $\Delta S_k \ge 1$ always, and it is *exact* on the algebraic observables that matter: scale-linear, quadratic, polynomial.

**Positioning against Jackson $q$-calculus.** Formally,

$$\mathcal{D}_{\mathcal{R}} F(k) = \big(D_q f\big)(S_k)\big|_{q = b}$$

where $D_q f(x) = \frac{f(qx) - f(x)}{(q-1)x}$ is the classical Jackson $q$-derivative. The **identification** means every Jackson $q$-derivative theorem on geometric grids transfers to ZRC shell-by-shell. But ZRC differs in its *domain* and *interpretation*:

- **Structural $q = b$**, not formal $q$. The factor $b$ is an amplification constant of the physical/system shell, not a formal parameter.
- **Zero-free domain**. Jackson calculus operates on zero-inclusive $\mathbb{R}$, permitting $f(x) - f(0)$ terms; ZRC never encounters $f(0)$ because zero is not in any shell.
- **No $q \to 1$ limit**. The classical recovery of ordinary differentiation requires letting $q \to 1$, which re-imports continuum and $0/0$. ZRC replaces this limit with *derived refinement*: resolution improves by increasing $k$, not by adjusting $q$.

**Lean declaration.** `ZeroRegiment.regimentDerivative` (base module).

### 3.3 Explicit Derivatives and Operator Identities

The full catalog of ZRC derivatives, with the Lean declaration that formalizes each:

| Observable | Explicit Derivation | Lean 4 Declaration |
| :--- | :--- | :--- |
| **Constant** $F(k) = \beta$ | $\mathcal{D}_{\mathcal{R}}(\beta)(k) = 0$ | Special case of `regiment_derivative_scale_linear` |
| **Scale-Linear** $F(k) = \alpha S_k + \beta$ | $\mathcal{D}_{\mathcal{R}}(\alpha S_k + \beta)(k) = \alpha$ | `regiment_derivative_scale_linear` (base) |
| **Quadratic shell** $F(k) = S_k^2$ | $\mathcal{D}_{\mathcal{R}}(S_k^2)(k) = S_k(b + 1)$ | `quadratic_ceiling_derivative_identity` (combinatorics) |
| **General power** $F(k) = S_k^p$ ($p \ge 1$) | $\mathcal{D}_{\mathcal{R}}(S_k^p)(k) = S_k^{p-1} \sum_{j=0}^{p-1} b^j$ | Generalization in `04_COMBINATORICS_HARMONICS.md` |
| **Linearity** $\alpha F + \beta G$ | $\mathcal{D}_{\mathcal{R}}(\alpha F + \beta G)(k) = \alpha\,\mathcal{D}_{\mathcal{R}} F(k) + \beta\,\mathcal{D}_{\mathcal{R}} G(k)$ | Immediate from numerator linearity over $\Delta S_k \ge 1$ |
| **∂₀-shifted Leibniz** $F \cdot G$ | $\mathcal{D}_{\mathcal{R}}(F \cdot G)(k) = F(k+1)\,\mathcal{D}_{\mathcal{R}} G(k) + G(k)\,\mathcal{D}_{\mathcal{R}} F(k)$ | `leibniz_numerator_shift` & `regiment_leibniz_product_rule` (operator) |

**Note the Leibniz shift.** The Leibniz rule is *not* the classical form $\mathcal{D}(FG) = F \mathcal{D}G + G \mathcal{D}F$. The first term carries $F(k+1)$, not $F(k)$. This is a genuine structural difference — see `02_OPERATOR_THEORY.md` §2 for why the shift is forced by the forward-difference construction.

### 3.4 Discrete Regiment Integral and Summation by Parts

**Regiment shell integral.** For $f : \mathbb{N} \to \mathbb{Z}$ and $m < n$,

$$\int_m^n f(k) \; d_{\mathcal{R}} S_k := \sum_{k=m}^{n-1} f(k) \cdot \Delta S_k$$

This is a finite weighted sum of integers — always computable, never improper, never requiring integration by limits.

**Discrete Fundamental Theorem** (`discrete_ftc_telescoping`, base module). Whenever $\Delta S_k \mid \delta F(k)$ for all $k$:

$$\int_0^n \mathcal{D}_{\mathcal{R}} F(k) \; d_{\mathcal{R}} S_k = F(n) - F(0)$$

**Summation by parts** (`summation_by_parts_shells`, operator module):

$$\sum_{k=0}^{n-1} F(k + 1)\,\delta G(k) = \big( F(n) G(n) - F(0) G(0) \big) - \sum_{k=0}^{n-1} G(k)\,\delta F(k)$$

The classical discrete summation-by-parts identity is

$$\sum_{k=0}^{n-1} F(k + 1)\,\Delta G(k) = \big( F(n) G(n) - F(0) G(0) \big) - \sum_{k=0}^{n-1} G(k)\,\Delta F(k)$$

ZRC's version **is exactly this**, with $\delta$ in place of $\Delta$. The novelty is not the identity — it is that $\delta$ is the *only* difference operator in ZRC, and the identity is therefore the *canonical* discrete integration by parts for the regiment calculus rather than a special case.

---

## 4. Anti-Fragmentation and Shell Combinatorial Laws

### 4.1 Valuation Conservation (`anti_fragmentation_valuation_bound`)

**Statement.** For every state $x \in \mathcal{S}_k$ and every prime power $p^e \mid x$ ($p \ge 2$):

$$2^e \le p^e \le x \le S_k \implies e \le \lfloor \log_2 S_k \rfloor$$

**Why this matters.** Classical number theory treats integers as infinitely fragmentable — every $x$ decomposes into independent prime-power components, and $v_p(x)$ can be arbitrarily large over $\mathbb{N}$. Inside any *fixed shell* $\mathcal{S}_k$, this infinite fragmentation is structurally barred. Valuation depth is bounded by shell height.

This is the **anti-fragmentation principle**: any multiplicative decomposition must pay for its depth in scale. A valuation growth beyond $\log_2 S_k$ forces $x$ above the ceiling, which triggers a governed $\partial_0$ transition to shell $k+1$. Valuation growth is not forbidden — it is *regimented*.

### 4.2 Geometric Shell Sums (`cumulative_ceiling_closed_form`, `cumulative_differential_equals_ceiling_span`)

**Statements.** For every regiment $\mathcal{R} = (S_0, b)$ and every $n$:

$$(b - 1) \sum_{k=0}^{n-1} S_k = S_n - S_0 = S_0(b^n - 1)$$

$$\sum_{k=0}^{n-1} \Delta S_k = S_n - S_0 = S_0(b^n - 1)$$

The first is the closed-form geometric series, but stated **without division**: $(b-1) \cdot \Sigma = S_n - S_0$ rather than $\Sigma = (S_n - S_0)/(b-1)$. This matters because in the zero-free substrate, we cannot assume $b - 1$ is invertible in the substrate — we only need it as a factor on the left. The second is the telescoping identity, formalized by induction with no closed-form division at all.

**Why this matters.** In classical geometric-series theory, we say $\sum_{k=0}^{n-1} q^k = (q^n - 1)/(q - 1)$ — treating $(q - 1)^{-1}$ as available. Over $\mathbb{N}$ (with no field structure), this invertibility fails. ZRC's integer version — multiply by $(b-1)$ rather than divide — is available over $\mathbb{N}$ unconditionally.

### 4.3 Scale-Invariant Radical Bound Failure (`finite_scale_domain_breaks_radical_bound`)

**Statement.** For every $m \ge 1$ and every shell with $S_k \ge 2^{6m}$, the coprime triple

$$a_m = 1, \qquad b_m = 2^{6m} - 1, \qquad c_m = 2^{6m}$$

lies in $\mathcal{S}_k^3$, satisfies $a_m + b_m = c_m$, $\gcd(a_m, b_m, c_m) = 1$, and $9 \mid b_m$, and the radical bound

$$\operatorname{rad}(a_m b_m c_m) \le 2 \cdot \frac{2^{6m} - 1}{3} < 2^{6m} = c_m$$

**Why this matters.** The classical *abc* conjecture says $c \le \operatorname{rad}(abc)^{1+\varepsilon}$ up to a scale factor $K_\varepsilon$. In flat ZFC, this is patched by an *external uncomputable constant* $K_\varepsilon$ — the tower $C(\delta)$ of ZRC's §1.1, exceeding Bekenstein capacity by a tower of exponents.

ZRC's Theorem 4.3 shows that *inside any fixed shell*, the **unpadded** inequality $c \le \operatorname{rad}(abc)$ fails permanently and constructively. There is no scale-invariant bound. The ZFC formalization preserves *abc* only by breaking scale invariance — importing $K_\varepsilon$ from outside the shell. **The failure is constructive and permanent; the patch is non-effective and external.** That asymmetry is what ZRC makes visible.

---

## 5. Non-Flat Triadic Metric Invariants ($\mathbb{T}^n$)

### 5.1 Balanced Triadic Registers

**Definition.** Over the balanced ternary polarity set $\mathbb{T} = \{-1, 0, +1\}$ with componentwise symmetric mod-3 operations:

$$(+1)\oplus(+1) = -1, \quad (-1)\oplus(-1) = +1, \quad (+1)\ominus(+1) = 0, \quad (+1)\oplus 0 = +1, \quad 0 \oplus x = x$$

and non-flat squared norm with **curvature defect** $\Delta \in \mathbb{Z}$:

$$\|u\|_\Delta^2 := \sum_{i=1}^{n} \big( u_i^2 + \mathbf{1}_{u_i \ne 0}\, \Delta \big)$$

$\Delta = 0$ recovers flat Hamming/Euclidean weight. $\Delta \ne 0$ charges every active polarity a proportional curvature offset.

### 5.2 Linear Parallelogram Discrepancy (`multi_trit_parallelogram_defect_linear`)

**Statement.** For $u = v = (+1, \dots, +1) \in \mathbb{T}^n$ and any $\Delta \in \mathbb{Z}$, $n \ge 1$:

$$\big(2\|u\|_\Delta^2 + 2\|v\|_\Delta^2\big) - \big(\|u \oplus v\|_\Delta^2 + \|u \ominus v\|_\Delta^2\big) = n(3 + 3\Delta)$$

**Why this matters.** Every flat Euclidean norm obeys the parallelogram law. The discrepancy $n(3 + 3\Delta)$ is the *exact* metric obstruction that forbids embedding $\mathbb{T}^n$ into any inner-product tensor space when $\Delta \ne -1$. It grows **linearly in register dimension $n$** — this is not an asymptotic effect, not a small perturbation, but a *strict* obstruction at every finite width.

### 5.3 Shell-Coupled Exponential Amplification (`shell_triadic_discrepancy_amplification`, `shell_coupled_triadic_discrepancy`)

**Statement.** Advancing across $\partial_0 : \mathcal{S}_k \to \mathcal{S}_{k+1}$ (i.e., going to the next shell) amplifies the metric obstruction by the exact regiment factor $b$:

$$\mathcal{E}_{\text{Euclid}}(S_{k+1}, \Delta) = b \cdot \mathcal{E}_{\text{Euclid}}(S_k, \Delta)$$

where $\mathcal{E}_{\text{Euclid}}(S, \Delta) = 2\|u\|_\Delta^2 + 2\|v\|_\Delta^2 - \|u \oplus v\|_\Delta^2 - \|u \ominus v\|_\Delta^2$ with $u = v \in \mathbb{T}^S$ (full capacity register at shell $S$).

**Why this matters.** The metric obstruction to flat geometry is not fixed once; it *scales with the shell*. A pipeline that tries to route triadic data through a flat inner-product stage pays an error proportional to $S_k(b-1)$ at shell $k$ — the discrepancy is unbounded in the shell ceiling. This is the geometric twin of the anti-fragmentation principle (§4): where valuation depth is bounded by shell height, metric obstruction *grows* with shell height. Both are fixed-stage projections failing at scale.

### 5.4 Polarization Non-Additivity (`multi_trit_polarization_defect_linear`)

**Statement.** Define the polarization numerator $P_\Delta(u, v) := \|u \oplus v\|_\Delta^2 - \|u \ominus v\|_\Delta^2$. For $u = v = (+1, \dots, +1) \in \mathbb{T}^n$:

$$P_\Delta(u \oplus u, v) - 2\,P_\Delta(u, v) = -n(3 + 3\Delta)$$

**Why this matters.** In any inner-product space, $4\langle u, v \rangle = P(u, v) := \|u+v\|^2 - \|u-v\|^2$, and $P$ is *bilinear*: doubling the first argument doubles $P$. ZRC's triadic registers violate additivity by the exact amount $-n(3+3\Delta)$. This is the sharpest form of the non-embeddability obstruction — not only does $\|\cdot\|_\Delta^2$ fail the parallelogram law, its induced "inner product candidate" fails bilinearity in the sharpest possible way.

### 5.5 Ultrametric–Archimedean Gluing Slack (`ultrametric_archimedean_gluing_slack`)

**Statement.** Let $(X, d)$ be a symmetric ultrametric space (satisfying the strong triangle inequality $d(x, z) \le \max(d(x, y), d(y, z))$). If distinct fiber points $p_1, p_2 \in X$ have $d(p_1, p_2) > r$ and a midpoint $\text{mid}$ lies within radius $r$ of $p_1$ ($d(p_1, \text{mid}) \le r$), then $\text{mid}$ is forced strictly outside radius $r$ of $p_2$:

$$d(p_2, \text{mid}) > r$$

**Why this matters.** This formalizes the classical impossibility of gluing $p$-adic (ultrametric) and Archimedean fibers with a single metric. A point interpolating between $p_1$ and something near $p_1$ cannot simultaneously sit near $p_2$ if $p_1$ and $p_2$ are far apart — the strong triangle inequality forbids it. This is the obstruction that forces *any* local-to-global pipeline mixing $p$-adic and Archimedean stages to pay a gluing error — and ZRC makes it a theorem rather than a folk observation.

---

## 6. What Zero-Regiment Calculus Does for Mathematics

The four modules together establish ZRC as a **constructive stratified analysis** that differs from classical analysis in five structural choices. Each choice has a broad mathematical consequence.

### 6.1 Constructive continuum without completeness

Classical analysis requires $\mathbb{R}$ — built as Cauchy sequences, Dedekind cuts, or completion of $\mathbb{Q}$ — to define continuity, limits, derivatives, and integrals. This requires a completed infinite line and hence a non-effective framework.

ZRC derives continuum-grade resolution from the *monotone refinement* of shells (Theorem 3.1 of the base paper): for any tolerance $\delta > 0$, pick a shell index $k > \log_b(1/(S_0 \delta))$ and work on $\mathcal{S}_k$. The resolution quantum $\delta_k = S_k^{-1}$ contracts geometrically. **No completed $\mathbb{R}$, no completeness axiom, no Cauchy sequences are required**. The continuum is *available*, constructively, at every finite shell.

**Consequence for constructive analysis.** ZRC offers an alternative to Bishop-style constructive analysis (which still relies on the completed real line for its standard development) and to Russian-style computable analysis (which formalizes computable reals but keeps the real line intact). ZRC's continuum is *derived from finite shells* rather than being a pre-existing object.

### 6.2 Anti-fragmentation as a structural principle

Classical number theory treats integers as infinitely fragmentable — every $x$ decomposes into independent prime-power components, and valuation depth can be arbitrarily large. ZRC makes this a *regimented* phenomenon: valuation depth is bounded by shell height, and exceeding the bound triggers a governed $\partial_0$ transition.

**Consequence for Diophantine geometry.** Scale-invariant *abc*-type bounds cannot hold *across* shells without external tower padding. Every effective proof pipeline must either (a) restrict to a fixed shell (in which case the *abc* bound fails constructively, as formalized), or (b) import an external uncomputable $K_\varepsilon$ (which is what classical ZFC proofs do). This is not a refutation of classical *abc* — it is a demonstration that the padding is doing the work.

### 6.3 Non-flat triadic geometry as a new tool

Classical geometry assumes flat inner-product spaces: the parallelogram law holds, polarization is bilinear, Euclidean embeddings exist. ZRC introduces balanced triadic registers $\mathbb{T}^n$ whose non-flat curvature defect $\Delta$ produces exact linear metric obstructions.

**Consequence for metric geometry.** The obstruction is *structural, not asymptotic*. Every finite-width register has a nonzero parallelogram discrepancy ($n(3+3\Delta)$), and the discrepancy grows linearly in width. This is a new class of geometric obstructions — distinct from the classical obstructions to isometric embedding (e.g., Nash's theorem asks when a *smooth* isometric embedding exists; ZRC asks when an *exact norm-preserving embedding* exists on a discrete non-flat register, and gives the answer in closed form).

### 6.4 ∂₀-shifted Leibniz algebra

The operator module formalizes an algebraic structure that is *almost* classical discrete calculus but differs by one crucial shift: the Leibniz rule uses $F(k+1) \mathcal{D}_{\mathcal{R}} G(k)$, not $F(k) \mathcal{D}_{\mathcal{R}} G(k)$. This shift is forced by the forward-difference construction and has downstream consequences: summation by parts, iterated $\partial_0$, and shell-coupled divergence all carry the shift.

**Consequence for discrete calculus.** Classical discrete calculus (forward difference, backward difference, summation by parts) is a special case with $\Delta S_k = 1$. ZRC's operator theory *generalizes* this to arbitrary positive weights $\Delta S_k$, and shows that the algebra remains cleanly manageable — no new obstructions to proving Leibniz, summation by parts, or power derivatives.

### 6.5 Closed-form computation without division

The combinatorics module proves exact integer identities — geometric series, cumulative differential span, quadratic shell derivative — *without* dividing by $(b - 1)$ or any other factor. Every identity is stated as a multiplication identity that holds over $\mathbb{N}$ unconditionally.

**Consequence for formal number theory.** In zero-dependency Lean 4 core, working with rational or real numbers requires an elaborate type-theoretic apparatus. Working over $\mathbb{N}$ with *multiplication-only* identities is vastly simpler and makes the formalization tractable. ZRC's combinatorics module demonstrates this: every theorem is a short induction over $\mathbb{N}$ with no division, no rationals, no reals, no limits. The full theory is available over $\mathbb{N}$.

---

## 7. Positioning Summary

ZRC is **not** a new branch of classical analysis — it is a *constructive restructuring* of classical analysis's substrate. The objects, operators, and identities are new at the level of primitive concepts; the theorems they prove are formally parallel to classical theorems but *available over $\mathbb{N}$ without completeness, division, or external constants*.

| Classical | ZRC Analog |
| :--- | :--- |
| $\mathbb{R}$ (completed line) | $\Omega_{\mathcal{R}}$ (graded shells + $\partial_0$) |
| $\Delta x \to 0$ (limit) | $\partial_0^m$ (iterated scale transition) |
| $f'(x)$ (derivative via limit) | $\mathcal{D}_{\mathcal{R}} F(k)$ (derivative via division by $\Delta S_k$) |
| $\int f\, dx$ (improper integral) | $\int f \, d_{\mathcal{R}} S_k$ (finite weighted sum) |
| Continuous Fourier / spectral analysis | Closed-form geometric sums + quadratic derivatives |
| Flat inner-product geometry | Non-flat triadic geometry with linear obstruction |
| Infinite prime-power fragmentation | Valuation depth bounded by shell height |
| Uncomputable tower $K_\varepsilon$ | Constructive shell-local failure (Thm 4.3) |

The four modules together provide a **complete constructive arithmetic-analytic-geometric substrate**, from which physics interpretations (like the aether framework in the sister repository `aether-volutions`) can be *derived* rather than postulated.

---

## 8. Cross-Reference Table

Every object, operator, or invariant mentioned in this document, with its Lean declaration and its documentation file:

| Object / Operator | Lean 4 Declaration | File |
| :--- | :--- | :--- |
| Finite-scale shell | `FiniteScaleShell` | Base module |
| Zero-regiment | `ZeroRegiment` | Base module |
| Shell ceiling $S_k$ | `ZeroRegiment.shellCeiling` | Base module |
| Shell differential $\Delta S_k$ | `ZeroRegiment.shellDifferential` | Base module |
| Overlay state | `OverlayState` | Base module |
| Active zero-overlay operator $\partial_0$ | `ZeroRegiment.partialZero` | Base module |
| Forward shift $\sigma$ | `sigmaShift` | `02_OPERATOR_THEORY.md` |
| Numerator difference $\delta$ | `deltaForward` | `02_OPERATOR_THEORY.md` |
| Regiment derivative $\mathcal{D}_{\mathcal{R}}$ | `ZeroRegiment.regimentDerivative` | Base module |
| Regiment integral | `ZeroRegiment.shellIntegralFromZero` | Base module |
| Discrete FTC | `discrete_ftc_telescoping` | Base module |
| Leibniz numerator identity | `leibniz_numerator_shift` | `02_OPERATOR_THEORY.md` |
| Regiment Leibniz rule | `regiment_leibniz_product_rule` | `02_OPERATOR_THEORY.md` |
| Summation by parts | `summation_by_parts_shells` | `02_OPERATOR_THEORY.md` |
| Iterated $\partial_0^m$ | `partialZeroIter` | `02_OPERATOR_THEORY.md` |
| Iterated $\partial_0$ props | `partialZeroIter_props` | `02_OPERATOR_THEORY.md` |
| Differential scaling | `shellDifferential_shift_scaling` | `02_OPERATOR_THEORY.md` |
| Shell-coupled discrepancy | `shell_coupled_triadic_discrepancy` | `02_OPERATOR_THEORY.md` |
| Discrepancy amplification | `shell_triadic_discrepancy_amplification` | `02_OPERATOR_THEORY.md` |
| Triadic register $\mathbb{T}^n$ | `Trit`, `uniformPosRegister` | Base module |
| Triadic norm $\|u\|_\Delta^2$ | `registerCurvedNormSq` | Base module |
| Parallelogram defect | `multi_trit_parallelogram_defect_linear` | Base module |
| Polarization numerator | `registerPolarization` | `03_METRIC_GEOMETRY.md` |
| Polarization defect | `single_trit_polarization_defect`, `multi_trit_polarization_defect_linear` | `03_METRIC_GEOMETRY.md` |
| Non-embeddability | `no_euclidean_inner_product_for_triadic_norm` | `03_METRIC_GEOMETRY.md` |
| Ultrametric gluing slack | `ultrametric_archimedean_gluing_slack` | `03_METRIC_GEOMETRY.md` |
| Geometric shell series | `cumulative_ceiling_closed_form` | `04_COMBINATORICS_HARMONICS.md` |
| Cumulative differential span | `cumulative_differential_equals_ceiling_span` | `04_COMBINATORICS_HARMONICS.md` |
| Quadratic shell derivative | `quadratic_ceiling_derivative_identity` | `04_COMBINATORICS_HARMONICS.md` |
| Valuation conservation | `anti_fragmentation_valuation_bound` | Base module |
| Radical bound failure | `finite_scale_domain_breaks_radical_bound` | Base module |
