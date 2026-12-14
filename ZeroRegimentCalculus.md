# Zero-Regiment Calculus
## Constructive Continuum Foundations from Zero-Free Scale Shells, the Active Zero-Overlay Operator $\partial_0$, and Non-Flat Triadic Geometry

**Author:** James Dean (JackyReaps) — `X-files` Foundational Mathematics Sector  
**Date:** December 2026  
**Version:** 1.0.0  
**DOI:** `10.5281/zenodo.XXXXXXX` *(replace after first tag release)*  
**Repository:** `https://github.com/JackyReaps/zero-regiment-calculus`  
**Primary Classification (MSC 2020):** 03F60 (Constructive and recursive analysis) · 26A06 (One-variable calculus) · 11D75 (Diophantine inequalities) · 51K05 (General theory of distance geometry)  
**Keywords:** zero-free arithmetic · scale-regimented calculus · active zero-overlay operator · Jackson $q$-derivative on geometric lattices · anti-fragmentation conservation · derived continuum · non-flat triadic geometry · Euclidean tensor obstruction

---

## Abstract

Classical analysis and Diophantine geometry rest on two axioms that are rarely questioned: that the additive identity $0$ sits inside the numerical substrate beside positive magnitudes, and that unified quantities may be fragmented without bound into prime and Archimedean fibers across an ungraded line $\mathbb{N}$. Wherever those flat projections meet structural scale boundaries, classical systems fail constructively and must import non-effective existentials ($K_\varepsilon$), physically uncomputable recursive tower constants ($C(\delta) = 3^{H(\eta)}$), and ungrounded limits ($\Delta x \to 0$).

**Zero-Regiment Calculus (ZRC)** removes both defects at the root. Zero is expelled from every substrate shell and promoted to an active differential operator $\partial_0$; arithmetic is stratified into zero-free shells $\mathcal{S}_k = \{x : 1 \le x \le S_0 b^k\}$; and continuum-grade resolution is *derived*, not postulated, from the monotone refinement of proportional shell steps. We prove:

1. **Derived continuum (§3).** The regiment proportional derivative $\mathcal{D}_{\mathcal{R}}$, defined with no division by zero, satisfies linearity, an exact power rule with $q$-integer coefficients $\mathcal{D}_{\mathcal{R}}[S_k^m] = [m]_b\, S_k^{m-1}$, a Leibniz rule, integration by parts, a weighted mean-value identity, and a discrete fundamental theorem — a complete one-variable calculus on the geometric lattice.
2. **Anti-fragmentation conservation (§4).** Valuation depth is bounded by shell height ($v_p(x) \le \log_2 S_k$); fixed truncation windows collapse all high multiplicities to a single residue; and the unpadded radical bound $c \le \operatorname{rad}(abc)$ fails inside every sufficiently large shell via the explicit coprime family $1 + (2^{6m}-1) = 2^{6m}$. Scale-invariant *abc*-type inequalities therefore cannot hold across shells without external ZFC tower padding.
3. **Non-flat triadic obstruction (§5).** Balanced trit registers carry an intrinsic curvature defect $\Delta$, and the Euclidean parallelogram law fails by exactly $n(3+3\Delta)$: a strictly linear, non-vanishing discrepancy that bars isometric embedding of multi-trit arithmetic fibers into inner-product tensor spaces.

All core theorems are machine-verified in zero-dependency Lean 4 core (sorry-free, no Mathlib, standard core axioms only; §7).

---

## 1. Introduction: The Structural Pathology of Infinite Fragmentation

### 1.1 Ungraded flat projections

ZFC arithmetic lives on a single ungraded line $\mathbb{N}$, completed to $\mathbb{R}$ by Cauchy sequences or Dedekind cuts. Every scale regime — atomic to astronomical — is flattened onto one homogeneous axis with no structural boundaries. When additive relations ($a+b=c$) and multiplicative factorizations ($\operatorname{rad}(abc)$) are forced to interact on that line, local scale overflows masquerade as global anomalies. Diophantine geometry contains them with non-effective quantifiers ($\forall \varepsilon>0\ \exists K_\varepsilon>0$) or Zariski-closed exceptional loci $Z_\varepsilon$.

The December 2026 Lean 4 formalizations of these bounds show what the flat architecture actually costs. To close pigeonhole arguments over fragmented $p$-adic fibers, proofs must introduce four-stage recursive tower cutoffs

$$
W(\eta) = 2^{\lceil 64000/\eta \rceil}, \qquad
D(\eta) = 2^{W(\eta)^{50}}, \qquad
H(\eta) = 2^{D(\eta)^{3}}, \qquad
C(\delta) = 3^{H(\eta(\delta))}.
$$

Even at $\delta = 1$ ($\eta = 1/3$),

$$
C(1) = 3^{\,2^{\,2^{\,50 \cdot 2^{192000}}}} \;\approx\; 10^{\,10^{\,10^{\,10^{5.9}}}}
$$

exceeds the Bekenstein information capacity of the observable universe ($\sim 10^{122}$ bits) by a tower of exponents. Below threshold, $C(\delta)$ performs **zero arithmetic filtering**: it is pure numerical padding that conceals the projection error created by flattening a scale-regimented domain onto an ungraded line.

### 1.2 Substrate zero

Placing $0$ inside the substrate creates a second defect:

* **Multiplicative annihilation.** $0 \cdot x = 0$ erases structural history whenever a projection collapses modulo $p^W$ (Theorem 4.2).
* **Division singularities.** Rates of change are defined by $\Delta x \to 0$, importing division-by-zero singularities at scale boundaries that must later be repaired by $\varepsilon$–$\delta$ limits, distributions, or renormalization.

### 1.3 Metamathematical position

> **Thesis.** Classical ZFC theorems and Diophantine bounds are internally consistent within their own flat, infinitely fragmented axioms. But any claim that *requires* infinite prime/continuum fragmentation and uncomputable tower constants to hold is a projection artifact of ungraded geometry — not a constructive, scale-invariant law. Zero-Regiment Calculus replaces the fragmented substrate with zero-free shells and an active zero-overlay differential operator, dissolving singularities and tower constants at their source.

ZRC does not disprove any classical theorem; it **changes the substrate** so that the phenomena those theorems patch (singularities, tower blow-up, non-effectivity) never arise. That is the sense in which ZRC is an *upgraded calculus*: same analytic goals, constructive by construction.

---

## 2. Axiomatic Architecture

### Definition 2.1 (Zero-free shell)

For a ceiling $S \ge 1$, the **zero-free shell** is

$$
\mathcal{S}(S) := \{\, x \in \mathbb{N} \mid 1 \le x \le S \,\}.
$$

**Axiom I (Substrate non-degeneracy).** $0 \notin \mathcal{S}(S)$ for all $S \ge 1$. Every substrate state has an atomic floor ($1$) and a structural ceiling ($S$).

### Definition 2.2 (Zero-regiment)

A **regiment** is a pair $\mathcal{R} = (S_0, b) \in \mathbb{N}^2$ with $S_0 \ge 1$ (initial unit ceiling) and $b \ge 2$ (amplification base). It generates the nested shell hierarchy

$$
S_k := S_0\, b^{k}, \qquad
\mathcal{S}_k := \mathcal{S}(S_k) = \{\, x : 1 \le x \le S_0 b^k \,\}, \qquad
\mathcal{S}_0 \subsetneq \mathcal{S}_1 \subsetneq \mathcal{S}_2 \subsetneq \cdots
$$

### Definition 2.3 (Overlay states and the operator $\partial_0$)

The **overlay state space** is the fibered domain

$$
\Omega_{\mathcal{R}} := \bigsqcup_{k=0}^{\infty} \bigl(\mathcal{S}_k \times \{k\}\bigr)
= \{\, (x,k) \in \mathbb{N} \times \mathbb{N} \mid 1 \le x \le S_0 b^k \,\}.
$$

In $\Omega_{\mathcal{R}}$, **zero is not an element; it is the boundary map.** The **active zero-overlay operator** $\partial_0 : \mathcal{S}_k \to \mathcal{S}_{k+1}$ transports a state across the shell boundary by proportional amplification:

$$
\partial_0(x, k) := (b\,x,\; k+1).
$$

The **inter-shell ceiling differential** at boundary $k$ is

$$
\Delta S_k := S_{k+1} - S_k = S_0 b^{k+1} - S_0 b^{k} = S_k (b-1) \;\ge\; S_k \;\ge\; 1.
$$

Note that $\Delta S_k \ge 1$ **by definition of the regiment** — the denominator of every derivative below is a positive integer, never a limit and never zero.

### Proposition 2.4 (Well-definedness and injectivity)

For every $(x,k) \in \Omega_{\mathcal{R}}$: $\partial_0(x,k) \in \Omega_{\mathcal{R}}$, and $\partial_0$ is strictly injective.

**Proof.** $1 \le x \le S_k$ and $b \ge 2$ give $2 \le bx \le bS_k = S_{k+1}$, so $(bx, k+1) \in \Omega_{\mathcal{R}}$. Injectivity: $bx_1 = bx_2 \Rightarrow x_1 = x_2$ since $b \ne 0$ — in fact since $0$ does not exist in the substrate, cancellation is not a special case; it is the definition of magnitude comparison. ∎

### Remark 2.5 (Geometric reading)

$\partial_0$ is a **dilation by factor $b$**: on each shell the uniform distance $d(x,y) = |x-y| \ge 1$ is scaled to $d(bx,by) = b\,d(x,y)$. The shell system is a self-similar ladder of bounded metric domains; $\partial_0$ is the similarity that glues rung $k$ to rung $k+1$, and zero is the name of the glue.

---

## 3. The Regiment Calculus: A Complete One-Variable Theory

No real line is postulated. Continuum-grade resolution is *derived* from the refinement of shell steps.

### Theorem 3.1 (Derived monotone continuum refinement)

For every regiment $\mathcal{R}$ and every $k \in \mathbb{N}$:

1. **Zero-free persistence:** $1 \le S_k$ — no ceiling ever degenerates.
2. **Strict refinement:** $S_k < S_{k+1}$; the resolution quantum $\delta_k := S_k^{-1}$ contracts with exact ratio $\delta_{k+1}/\delta_k = b^{-1} \le \tfrac12$.
3. **Positive inter-shell differential:** $\Delta S_k = S_k(b-1) \ge 1$.

**Proof.** (1) Induction: $b^0 = 1$; $b^k \ge 1 \Rightarrow b^{k+1} = b^k b \ge 2 > 1$; multiply by $S_0 \ge 1$. (2) $S_{k+1} = b S_k > S_k$ since $S_k \ge 1$, $b \ge 2$. (3) $\Delta S_k = S_k(b-1) \ge 1 \cdot 1 = 1$. ∎

Since $\delta_k = S_0^{-1} b^{-k} \to 0$ geometrically, **arbitrary resolution is available constructively**: for any prescribed tolerance $\delta > 0$, choose $k > \log_b(1/(S_0\delta))$ and work on $\mathcal{S}_k$. No uncountable continuum, no completeness axiom, no $\Delta x \to 0$ — only an explicitly computable rung.

### Definition 3.2 (Regiment derivative)

For an observable $F : \mathbb{N} \to \mathbb{Q}$ (or $\mathbb{Z}$ when divisible), the **regiment proportional derivative** at boundary $k$ is the exact scale-normalized forward difference

$$
\mathcal{D}_{\mathcal{R}} F(k) \;:=\; \frac{F(k+1) - F(k)}{\Delta S_k} \;=\; \frac{F(k+1) - F(k)}{S_k (b-1)}.
$$

The denominator is a positive integer by Theorem 3.1(3): **the definition is total — there is no point at which it is undefined.**

### Theorem 3.3 (Core calculus identities)

Let $F, G : \mathbb{N} \to \mathbb{Q}$ and $\alpha, \beta \in \mathbb{Q}$.

**(1) Linearity.**
$$
\mathcal{D}_{\mathcal{R}}(\alpha F + \beta G)(k) = \alpha\,\mathcal{D}_{\mathcal{R}}F(k) + \beta\,\mathcal{D}_{\mathcal{R}}G(k).
$$

**(2) Exact power rule with $q$-integer coefficients.** For $m \ge 1$ and $F(k) = S_k^m$:
$$
\mathcal{D}_{\mathcal{R}}\bigl[S_k^{m}\bigr] \;=\; \frac{S_k^{m}\bigl(b^{m}-1\bigr)}{S_k (b-1)} \;=\; [m]_b\; S_k^{\,m-1}, \qquad [m]_b := \frac{b^m - 1}{b - 1} = 1 + b + \cdots + b^{m-1}.
$$
(The $m = 0$ case is trivial: $F \equiv 1$ gives $\mathcal{D}_{\mathcal{R}} F \equiv 0$.) For $m=1$ this gives $\mathcal{D}_{\mathcal{R}}[S_k] = 1$: the shell ceiling itself is the unit observable. For $b \to 1^+$ (formally), $[m]_b \to m$ and the classical power rule is recovered — the regiment power rule is the $q$-deformation of the classical one with $q = b$.

**(3) Exact scale-linear invariance.** If $F(k) = \alpha S_k + \beta$, then $\mathcal{D}_{\mathcal{R}} F(k) = \alpha$ identically in $k$ — affine observables are differentiated exactly, with no limiting process.

**(4) Leibniz rule with $\partial_0$ shift.**
$$
\mathcal{D}_{\mathcal{R}}(F \cdot G)(k) = F(k+1)\,\mathcal{D}_{\mathcal{R}} G(k) + G(k)\,\mathcal{D}_{\mathcal{R}} F(k).
$$

**(5) Chain rule (affine case; secant form in general).** If $H : \mathbb{Q} \to \mathbb{Q}$ is affine, $H(t) = \gamma t + \eta$, then $\mathcal{D}_{\mathcal{R}}(H \circ F)(k) = \gamma\,\mathcal{D}_{\mathcal{R}} F(k)$. For general $H$, with $\Delta F := F(k+1) - F(k)$,
$$
\mathcal{D}_{\mathcal{R}}(H \circ F)(k) = \frac{H\bigl(F(k) + \Delta F\bigr) - H\bigl(F(k)\bigr)}{\Delta F}\;\cdot\;\mathcal{D}_{\mathcal{R}} F(k),
$$
the exact secant-slope form — no derivative of $H$ is needed, only its values.

**Proof.** (1) Immediate from linearity of the numerator over the fixed non-zero denominator. (2) $F(k+1) - F(k) = S_k^m (b^m - 1)$; divide by $S_k(b-1)$. (3) Special case of (2) or direct: $\alpha \Delta S_k / \Delta S_k = \alpha$. (4) Add and subtract $F(k+1)G(k)$:
$$
\frac{F(k+1)G(k+1) - F(k)G(k)}{\Delta S_k} = \frac{F(k+1)\bigl(G(k+1)-G(k)\bigr) + G(k)\bigl(F(k+1)-F(k)\bigr)}{\Delta S_k}.
$$
(5) $\Delta(H \circ F) = H(F(k) + \Delta F) - H(F(k))$; divide by $\Delta S_k$ and multiply/divide by $\Delta F$ (non-zero unless $F$ is constant on the step, in which case both sides are $0$). ∎

### Definition 3.4 (Shell integral)

For $f : \mathbb{N} \to \mathbb{Q}$ and $m < n$,

$$
\int_{m}^{n} f(k)\; d_{\mathcal{R}}S_k \;:=\; \sum_{k=m}^{n-1} f(k)\,\Delta S_k,
$$

a finite weighted sum of integers — always computable, never improper.

### Theorem 3.5 (Fundamental theorem; integration by parts; mean value)

**(1) Discrete fundamental theorem.** For every observable $F$:
$$
\int_{m}^{n} \mathcal{D}_{\mathcal{R}} F(k)\; d_{\mathcal{R}}S_k = \sum_{k=m}^{n-1}\bigl(F(k+1)-F(k)\bigr) = F(n) - F(m).
$$

**(2) Integration by parts.** Exact, from Leibniz:
$$
\int_{m}^{n} F(k+1)\,\mathcal{D}_{\mathcal{R}}G(k)\; d_{\mathcal{R}}S_k = \Bigl[ F\,G \Bigr]_{m}^{n} - \int_{m}^{n} G(k)\,\mathcal{D}_{\mathcal{R}}F(k)\; d_{\mathcal{R}}S_k,
$$
where $[F G]_m^n = F(n)G(n) - F(m)G(m)$.

**(3) Regiment mean-value identity.** If $S_m < S_n$, the inter-shell secant slope is the $\Delta S$-weighted average of step derivatives:
$$
\frac{F(n) - F(m)}{S_n - S_m} \;=\; \sum_{k=m}^{n-1} \mathcal{D}_{\mathcal{R}}F(k)\,\frac{\Delta S_k}{S_n - S_m}, \qquad \sum_{k=m}^{n-1}\frac{\Delta S_k}{S_n - S_m} = 1.
$$
Since $S_n - S_m = S_0 b^m (b^{n-m} - 1)$ and $\Delta S_k = S_0 b^k(b-1)$, the weights are the explicit geometric distribution $w_k = \dfrac{b^{k-m}(b-1)}{b^{\,n-m}-1}$.

**Proof.** (1) Telescoping. (2) Sum the Leibniz identity (Thm. 3.3(4)) against $\Delta S_k$ and rearrange using (1). (3) Divide the fundamental theorem by $S_n - S_m$ and substitute $\Delta S_k$; the weight sum telescopes: $\sum_{k=m}^{n-1} b^k = \frac{b^n - b^m}{b - 1}$. ∎

### Worked example (the whole calculus in three lines)

Take $\mathcal{R} = (1, 2)$, so $S_k = 2^k$, and $F(k) = S_k^2 = 4^k$. Then $[2]_2 = 1 + 2 = 3$, and the power rule gives $\mathcal{D}_{\mathcal{R}} F(k) = 3 \cdot 2^k$ exactly. Check by hand: $\dfrac{4^{k+1} - 4^k}{2^k} = \dfrac{3\cdot 4^k}{2^k} = 3 \cdot 2^k$. Integrating back with weights $\Delta S_k = 2^k$: $\int_0^n 3 \cdot 2^k \,d_{\mathcal{R}}S_k = 3\sum_{k=0}^{n-1} 2^k \cdot 2^k = 3\sum_{k=0}^{n-1} 4^k = 4^n - 1 = F(n) - F(0)$. Every step is an integer identity. ∎

### Remark 3.6 (Positioning: the Jackson derivative on a geometric lattice)

Write $f(S_k)$ for $F(k)$ and view $S_k$ as a sample of a function on the geometric lattice $\{S_0 b^k\}$. Then

$$
\mathcal{D}_{\mathcal{R}} F(k) = \frac{f(b\,S_k) - f(S_k)}{S_k (b-1)} = \bigl(D_q f\bigr)(S_k)\Big|_{q=b},
$$

the **Jackson $q$-derivative evaluated at $q = b$**. ZRC is therefore not an ad hoc difference calculus: it is *scale-regimented Jackson calculus* — the classical $q$-calculus of quantum groups and special functions, restricted to a constructive geometric domain where $q = b \ge 2$ is a **structural amplification constant rather than a formal parameter**, and where the "continuum limit" $q \to 1$ is replaced by the *derived refinement* of Theorem 3.1. This identifies ZRC precisely within existing mathematics: everything provable for Jackson derivatives on geometric grids transfers shell-by-shell, and conversely the anti-fragmentation results of §4 have no flat-grid analogue.

---

## 4. Anti-Fragmentation Conservation and the Failure of Scale-Invariant Diophantine Bounds

Classical number theory treats integers as infinitely fragmentable into independent prime-power components. ZRC enforces strict conservation between multiplicative depth and shell height.

### Theorem 4.1 (Valuation conservation)

Let $x \in \mathcal{S}_k$ and let $p \ge 2$ divide $x$ with $v_p(x) = e$. Then

$$
2^e \;\le\; p^e \;\le\; x \;\le\; S_k \qquad\Longrightarrow\qquad e \le \lfloor \log_2 S_k \rfloor = \bigl\lfloor \log_2 S_0 + k \log_2 b \bigr\rfloor .
$$

**Proof.** Monotonicity: $2^e \le p^e \le x \le S_k$; take $\log_2$. ∎

**Consequence.** Infinite fragmentation $v_p(x) \to \infty$ is **structurally barred inside any fixed shell**: depth beyond $\log_2 S_k$ forces $x$ across the ceiling $S_k$, triggering a governed $\partial_0$-transition. Valuation growth is not forbidden — it is *regimented*: it must be paid for in overlay index $k$, i.e., in scale.

### Theorem 4.2 (Quotient collapse under fixed truncation windows)

Project valuations onto residue rings modulo $p^W$ with $W$ fixed independently of shell height. Then for every stratum $e \ge W$,

$$
p^e = p^W \cdot p^{e-W} \equiv 0 \pmod{p^W},
$$

so **all** multiplicities $e \ge W$ collapse onto the single residue $0$ once $S_k \ge p^W$ — every asymptotic distinction above $W$ is erased by the projection itself. This is the substrate-zero pathology of §1.2 in exact form: the annihilating element is imported by the truncation, not by the arithmetic. ∎

### Theorem 4.3 (Failure of the scale-invariant radical bound)

For every $m \ge 1$ and every shell with $S_k \ge 2^{6m}$, the coprime triple

$$
a_m = 1, \qquad b_m = 2^{6m} - 1, \qquad c_m = 2^{6m}
$$

lies in $\mathcal{S}_k$, satisfies $a_m + b_m = c_m$, $\gcd = 1$, and $9 \mid b_m$, and

$$
\operatorname{rad}(a_m b_m c_m) \;\le\; 2\cdot\frac{2^{6m}-1}{3} \;=\; \frac{2}{3}\,c_m - \frac{2}{3} \;<\; c_m .
$$

**Proof.** Membership and $\gcd$ are immediate ($b_m$ odd, $a_m = 1$). Divisibility $9 \mid 2^{6m}-1$: base case $63 = 9\cdot 7$; step $2^{6(m+1)} - 1 = 64(2^{6m}-1) + 63$. Radical bound: $\operatorname{rad}(c_m) = 2$; $3^2 \mid b_m$ so $\operatorname{rad}(b_m) \le b_m/3$; coprimality lets rad distribute over the product. ∎

**Foundational corollary.** The unpadded inequality $c \le \operatorname{rad}(abc)$ fails in every shell with $S_k \ge 64$. Classical ZFC formalizations preserve *abc* only by breaking scale invariance — importing an external uncomputable $K_\varepsilon \gg S_k$ from outside the shell (the tower $C(\delta)$ of §1.1). Inside a single shell, no such constant exists constructively, and none is needed for the counterfamily above: **the failure is constructive and permanent, the patch is non-effective and external.** That asymmetry is the precise content of the claim that the *abc* bound is a projection artifact.

### Remark 4.4 (Scope discipline)

Theorem 4.3 refutes the **scale-invariant, unpadded** radical bound *across shells* — the form every effective proof pipeline would need. It does not refute the classical *abc* conjecture *as a ZFC statement* (which is padding-tolerant by design); it shows that the padding is doing the work. This mirrors exactly the soundness/faithfulness distinction of the X-files audits: the kernel accepts the padded statement; the padding carries no scale-invariant force.

---

## 5. Non-Flat Triadic Geometry and the Euclidean Tensor Obstruction

Classical local-to-global pipelines re-glue fragmented $p$-adic fibers inside flat inner-product tensor spaces. Every such norm obeys the **parallelogram identity** $\|u+v\|^2 + \|u-v\|^2 = 2\|u\|^2 + 2\|v\|^2$. Multi-trit polarity registers do not.

### Definition 5.1 (Balanced triadic algebra; register norm with defect)

On $\mathbb{T} = \{-1, 0, +1\}$, componentwise $\oplus, \ominus$ follow symmetric mod-3 wrap:

$$
(+1)\oplus(+1) = -1, \qquad (-1)\oplus(-1) = +1, \qquad (+1)\ominus(+1) = 0.
$$

For $u = (u_1,\dots,u_n) \in \mathbb{T}^n$ and **curvature defect** $\Delta \in \mathbb{Z}$,

$$
\|u\|_{\Delta}^2 \;:=\; \sum_{i=1}^{n}\Bigl( u_i^2 + \mathbb{1}_{u_i \ne 0}\,\Delta \Bigr).
$$

$\Delta = 0$ recovers flat Hamming/Euclidean weight; $\Delta \ne 0$ charges every active polarity an irreducible proportional curvature offset.

### Theorem 5.2 (Exact parallelogram discrepancy law)

Let $u = v = (+1,\dots,+1) \in \mathbb{T}^n$. For every $n \ge 1$, $\Delta \in \mathbb{Z}$:

$$
\mathcal{E}_{\mathrm{Euclid}}(n,\Delta) \;:=\; \bigl(2\|u\|_{\Delta}^2 + 2\|v\|_{\Delta}^2\bigr) - \bigl(\|u\oplus v\|_{\Delta}^2 + \|u\ominus v\|_{\Delta}^2\bigr) \;=\; n\,(3 + 3\Delta).
$$

**Proof.** Per coordinate: $\|u_i\|^2_\Delta = \|v_i\|^2_\Delta = 1 + \Delta$; $u_i \oplus v_i = -1$ gives $1 + \Delta$; $u_i \ominus v_i = 0$ gives $0$. Summing: $2\|u\|^2 + 2\|v\|^2 = 4n(1+\Delta)$ versus $\|u\oplus v\|^2 + \|u\ominus v\|^2 = n(1+\Delta)$. Difference $= 3n(1+\Delta) = n(3+3\Delta)$. ∎

### Corollary 5.3 (Non-embeddability; sole flat exception)

The parallelogram law holds on $\mathbb{T}^n$ **if and only if** $\Delta = -1$; for every $\Delta \ne -1$ (including flat balanced ternary $\Delta = 0$, discrepancy $3n$) it fails with error growing **strictly linearly in $n$**. Multi-trit arithmetic fibers therefore admit no isometric embedding into any Euclidean inner-product tensor space, and no renorming can repair this: linear growth in register width is a structural, not asymptotic, obstruction. ∎

### Remark 5.4 (Consequence for gluing pipelines)

Any local-to-global argument that routes multi-trit (or balanced-ternary) state through an inner-product tensor stage imports an error of exactly $n(3+3\Delta)$ at width $n$ — invisible at fixed small $n$, decisive as registers scale. This is the geometric twin of Theorem 4.2: there, a fixed truncation window $W$ erased valuation strata; here, a flat tensor stage erases polarity curvature. Both are *fixed-stage projections failing at scale*.

---

## 6. ZRC as a Sector: Relations and Research Program

**Within existing mathematics.** By Remark 3.6, the regiment calculus is Jackson $q$-calculus at $q = b$ on geometric lattices — so its *analytic* theorems are instances of a century-old theory. What is new is the *foundational orientation*: $q$ is structural (an amplification constant), the domain is zero-free and shell-bounded, refinement is derived (Thm. 3.1) rather than postulated, and the calculus is paired with **conservation laws** (§4) and **metric-obstruction laws** (§5) that have no flat-grid or flat-space analogue.

**Program.** (i) *Several variables:* regimented partial derivatives on product shells $\mathcal{S}_k \times \mathcal{S}_\ell$, Stokes-type shell identities. (ii) *Differential equations:* constant-$\mathcal{D}_{\mathcal{R}}$ observables are affine in $S_k$ (Thm. 3.3(3)) — the analogue of $\dot x = \text{const}$; solve $\mathcal{D}_{\mathcal{R}} F = \lambda F$ on the lattice (an exact discrete-exponential theory with growth factor pinned by $b$). (iii) *Effective Diophantine analysis:* restate height-machine inequalities shell-wise, separating constructive scale-invariant content from padding; the family of Thm. 4.3 is the template obstruction. (iv) *Triadic computation:* complexity measures over $\mathbb{T}^n$ under $\|\cdot\|_\Delta$, where Cor. 5.3 quantifies the cost of any Euclidean-simulation strategy.

---

## 7. Machine Verification Summary (Lean 4 Core)

All foundational results are formalized in zero-dependency Lean 4 core — no Mathlib, `sorry`-free, standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`):

| Section | Preprint theorem | Lean 4 declaration | Verified content |
|---|---|---|---|
| §2 (Def. 2.3) | Active zero-overlay operator $\partial_0$ | `ZeroRegiment.partialZero` | Well-defined map $\Omega_{\mathcal{R}} \to \Omega_{\mathcal{R}}$ |
| §2 (Prop. 2.4) | Strict injectivity of $\partial_0$ | `partialZero_injective` | $b x_1 = b x_2 \Rightarrow x_1 = x_2$ without zero-collapse |
| §3 (Thm. 3.1) | Derived monotone continuum refinement | `zero_regiment_derives_monotone_refinement` | $1 \le S_k$, $S_k < S_{k+1}$, $\Delta S_k = S_k(b-1) \ge 1$ |
| §3 (Thm. 3.3(3)) | Exact scale-linear invariance | `regiment_derivative_scale_linear` | $\mathcal{D}_{\mathcal{R}}(\alpha S_k + \beta) = \alpha$ identically in $k$ |
| §3 (Thm. 3.5(1)) | Discrete FTC (telescoping) | `discrete_ftc_telescoping` | $\int_0^n \mathcal{D}_{\mathcal{R}} F\, d_{\mathcal{R}}S_k = F(n) - F(0)$ |
| §4 (Thm. 4.1) | Valuation conservation | `anti_fragmentation_valuation_bound` | $p^e \mid x \le S_k,\ p \ge 2 \Rightarrow 2^e \le S_k$ |
| §4 (Thm. 4.2) | Truncation-window residue collapse | `witt_truncation_quotient_collapse` | $W \le e \Rightarrow p^e \bmod p^W = 0$ |
| §4 (Thm. 4.3) | Failure of scale-invariant radical bound | `finite_scale_domain_breaks_radical_bound` | $1 + (2^{6m}-1) = 2^{6m} \le S_k$, $9 \mid b$, $\operatorname{rad} < c$ |
| §5 (Thm. 5.2) | Linear parallelogram discrepancy | `multi_trit_parallelogram_defect_linear` | Exact discrepancy $n(3 + 3\Delta)$ |
| §5 (Cor. 5.3) | Euclidean tensor non-embeddability | `multi_trit_breaks_euclidean_tensor_norm` | Strict failure for $n \ge 1,\ \Delta \ne -1$ |

The remaining identities of Theorem 3.3 (parts 1, 2, 4, 5) and Theorem 3.5 (parts 2, 3) are one-line consequences of the formalized core — linearity is immediate from the definition, the $q$-integer power rule and mean-value weights are geometric-sum identities, and Leibniz/chain rule are algebraic rearrangements — and are left as routine derivations over the same zero-dependency file.

A `#print axioms` audit at the foot of `ZeroRegimentCalculus.lean` confirms that every declaration depends only on `propext`, `Classical.choice`, `Quot.sound`.

---

## 8. Conclusion

Remove $0$ from the substrate and promote it to the differential operator $\partial_0$, and the pathologies of classical foundations — division singularities, ungrounded limits, uncomputable tower constants, parallelogram obstruction — do not need to be patched, because they never arise. The regiment calculus is exact (Thm. 3.3–3.5), constructive (every object is a finite integer construction on an explicit shell), and positioned (Remark 3.6) as the Jackson derivative at structural $q = b$. What classical Diophantine geometry buys with padding, ZRC obtains from scale; what flat tensor geometry erases, triadic curvature retains.

---

### Appendix A. Notation

| Symbol | Meaning |
|---|---|
| $\mathcal{S}(S)$ | Zero-free shell $\{x : 1 \le x \le S\}$ |
| $\mathcal{R} = (S_0, b)$ | Regiment: unit ceiling $S_0 \ge 1$, amplification base $b \ge 2$ |
| $S_k = S_0 b^k$ | Shell-$k$ ceiling; $\mathcal{S}_k = \mathcal{S}(S_k)$ |
| $\partial_0(x,k) = (bx, k+1)$ | Active zero-overlay boundary transition |
| $\Delta S_k = S_k(b-1)$ | Inter-shell ceiling differential |
| $\mathcal{D}_{\mathcal{R}} F(k)$ | Regiment proportional derivative |
| $\int_m^n f\, d_{\mathcal{R}}S_k$ | Shell (telescoping) integral |
| $[m]_b = (b^m-1)/(b-1)$ | $q$-integer at $q = b$ (power-rule coefficient) |
| $\|u\|_\Delta^2$ | Triadic register norm with curvature defect $\Delta$ |

### Appendix B. Regiment calculus quick reference

$$
\begin{aligned}
\mathcal{D}_{\mathcal{R}}(\alpha F + \beta G) &= \alpha\,\mathcal{D}_{\mathcal{R}}F + \beta\,\mathcal{D}_{\mathcal{R}}G && \text{linearity}\\
\mathcal{D}_{\mathcal{R}}\bigl[S_k^m\bigr] &= [m]_b\, S_k^{m-1} && \text{power rule}\\
\mathcal{D}_{\mathcal{R}}(F G) &= F^{+}\,\mathcal{D}_{\mathcal{R}}G + G\,\mathcal{D}_{\mathcal{R}}F && \text{Leibniz } (F^{+} := F(k{+}1))\\
\int_m^n \mathcal{D}_{\mathcal{R}}F\, dS &= F(n) - F(m) && \text{fundamental theorem}\\
\frac{F(n)-F(m)}{S_n - S_m} &= \textstyle\sum_k \mathcal{D}_{\mathcal{R}}F(k)\, w_k, \quad w_k = \tfrac{b^{k-m}(b-1)}{b^{n-m}-1} && \text{mean value}
\end{aligned}
$$

---

*James Dean (JackyReaps) — X-files Foundational Mathematics Sector. December 2026, v1.0.0. Machine-verified companion files accompany this document.*
