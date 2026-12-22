# Hypercube Projection & the 3-State LSB-First Carry Transducer
## Paper 08 — Hypercube Carry Transducer of the `collatz/` Proof Stack

**Rotational Degrees of Freedom, Peano Dimensional Collapse, and 2-Adic Carry-Lock Obstructions**

---

**Paper 08 — Foundational, Geometric & Arithmetic Synthesis of the `collatz/` Proof Stack (`zero-regiment-calculus`)**
**Author:** James Dean (JackyReaps)
**Repository:** `JackyReaps/zero-regiment-calculus`
**Formal Companions:** `collatz/ZeroRegimentCollatz.lean`, `collatz/ZeroRegimentCylinder.lean`, `collatz/ZeroRegimentBitLock.lean`, `collatz/ZeroRegimentCarry.lean`, `collatz/CollatzTransducer.lean` (Lean 4 `v4.14.0`, zero dependencies, zero `sorryAx`)

---

## 1. Purpose & Epistemological Scope

In its classical 1-dimensional scalar formulation over $\mathbb{N}$, the Syracuse map
$$T(n) = \frac{3n + 1}{2^{v_2(3n+1)}}, \qquad n \in \mathbb{N}_{\text{odd}}$$
acts as a lossy kernel: arithmetic addition and division compress local bit-level provenance into a single integer magnitude, fusing local modular invariants with global cross-shell carry propagation into one undifferentiated $\forall n \in \mathbb{N}$ termination claim.

This module decouples the 1-dimensional scalar trajectory into a **2-degree-of-freedom (2-DOF) bit-stream and carry-register system** $(c_i, b_i)$:

1. **Hypercube Coordinate Projection** ($\pi_d, \sigma$): embeds integers into $d$-dimensional Hamming-metric binary hypercubes $Q_d = (\{0, 1\}^d, E_d)$ (specifically the 4D tesseract $Q_4$ and 6D hexeract $Q_6$), proving that scalar multiplication by $2$ commutes with an exact coordinate left-shift.
2. **Finite-State Carry Transducer** ($\mathcal{M}$): replaces naive cyclic-group quotients with a well-defined 3-state LSB-first Mealy transducer over carry states $Q = \{0, 1, 2\}$, proving exact arithmetic faithfulness ($2^s \cdot T(n) = 3n + 1$) and verifying the two primary local boundary witnesses ($r = 21 \pmod{64}$ and $n \equiv 5 \pmod 8$).

---

## 2. Hypercube Bit-Vector Isomorphism ($Q_d$)

Scalar multiplication $\Phi_d(n) = 2^d n$ maps $\mathbb{N}$ injectively into the arithmetic progression $2^d \mathbb{N}$, preserving all cycle lengths without introducing artificial loops. To recover the exact geometric edge structure of a $d$-dimensional hypercube graph $Q_d = (V_d, E_d)$ — where $V_d = \{0, 1\}^d$ has $|V_d| = 2^d$ vertices and $(u, v) \in E_d \iff d_H(u, v) = 1$ — we define the bit-coordinate projection and left-shift operators.

### 2.1 Definitions

- **Bit-Coordinate Projection** ($\pi_d : \mathbb{N} \to \{0, 1\}^d$): for dimension $d \ge 1$ and $n \in \mathbb{N}$, let $b_i(n) = \lfloor n / 2^i \rfloor \bmod 2$ denote the $i$-th binary digit of $n$. Then:
  $$\pi_d(n) = (b_0(n), b_1(n), \dots, b_{d-1}(n)) \in V_d$$
  such that $n \equiv \sum_{i=0}^{d-1} b_i(n)\, 2^i \pmod{2^d}$.

- **Hypercube Left-Shift Operator** ($\sigma_d : V_d \to V_d$): on $V_d = \{0, 1\}^d$, define the orthogonal coordinate shift:
  $$\sigma_d(v_0, v_1, \dots, v_{d-1}) = (0, v_0, v_1, \dots, v_{d-2})$$
  which translates every coordinate one dimensional axis outward ($v_i \mapsto v_{i+1}$), anchors the inner floor $v_0 = 0$, and ejects the top coordinate $v_{d-1}$ across the $2^d$ shell boundary.

### 2.2 Commutation Theorem

**Theorem 2.1 (`mul_two_commutes_sigma`).** For all $d \ge 1$ and all $n \in \mathbb{N}$, scalar multiplication by $2$ on $\mathbb{N}$ commutes with the hypercube shift operator $\sigma_d$ on $Q_d$:
$$\pi_d(2n) = \sigma_d(\pi_d(n)).$$

*Proof.* At coordinate $i = 0$, $b_0(2n) = (2n) \bmod 2 = 0 = (\sigma_d(\pi_d(n)))_0$. For $1 \le i \le d - 1$,
$$b_i(2n) = \left\lfloor \frac{2n}{2^i} \right\rfloor \bmod 2 = \left\lfloor \frac{n}{2^{i-1}} \right\rfloor \bmod 2 = b_{i-1}(n) = (\sigma_d(\pi_d(n)))_i. ∎$$

### 2.3 Tesseract ($Q_4$) Facet Partition & Hexeract ($Q_6$) Shell Threshold

| Dimension $d$ | Hypercube Structure | Vertices ($2^d$) | Facets ($2d$) | Arithmetic & Structural Role |
|---|---|---|---|---|
| $d = 1$ | Line Segment ($Q_1$) | 2 | 2 | Inner core floor separating odd core ($b_0 = 1$) from even carry shift ($b_0 = 0$) |
| $d = 3$ | Cube ($Q_3$) | 8 | 6 | Partitions $\mathbb{N}$ into 8 disjoint residue rays $\mathbb{Z}/8\mathbb{Z}$ (4 odd rails, 4 even shifts) |
| $d = 4$ | Tesseract ($Q_4$) | 16 | 8 | Bounded by 8 cubical 3-facets $F_{i,\epsilon} = \{v \in V_4 :\; v_i = \epsilon\}$, locking the 8 modular rails across the $b_3$ axis |
| $d = 6$ | Hexeract ($Q_6$) | 64 | 12 | Lowest power of 2 admitting a nontrivial odd predecessor: $\frac{2^6 - 1}{3} = 21$ |

---

## 3. Mixed-Radix Seam Coupling & Why $\mathbb{Z}/64\mathbb{Z}$ Is Not Standalone

Decomposing an arbitrary integer $n \in \mathbb{N}$ across the $2^6 = 64$ shell boundary yields a local 6-bit phase $r \in \{0, \dots, 63\}$ and an upper reservoir $W \in \mathbb{N}$:
$$n = 64W + r.$$
Applying $3n + 1$ produces:
$$3(64W + r) + 1 = 192W + 3r + 1 = 64(3W + c_{\text{out}}) + r', \qquad c_{\text{out}} = \left\lfloor \frac{3r + 1}{64} \right\rfloor \in \{0, 1, 2\}.$$
Consequently, the 2-adic valuation $s = v_2(3n + 1) = v_2(192W + 3r + 1)$ depends directly on $W$ whenever $3r + 1 \equiv 0 \pmod{64}$ (specifically at $r = 21$, where $3(21) + 1 = 64$ and $s = 6 + v_2(3W + 1)$). Therefore, the transition $r \to r'$ is **not** a closed function on $\mathbb{Z}/64\mathbb{Z}$ alone; the exact finite-state representation must track the carry register sequentially across all bit positions.

---

## 4. The 3-State LSB-First Sequential Carry Transducer ($\mathcal{M}$)

Define the deterministic Mealy transducer $\mathcal{M} = (Q, \Sigma, \delta, \lambda, q_0)$ where:

- **Carry State Space:** $Q = \{0, 1, 2\}$ (representing the arithmetic carry propagated into bit position $i$).
- **Alphabet:** $\Sigma = \{0, 1\}$ (binary digits fed least-significant bit first, $i = 0, 1, 2, \dots$).
- **Initial State:** $q_0 = 1$ (encoding the $+1$ constant in $3n + 1$).
- **Transition** ($\delta : Q \times \Sigma \to Q$) & **Output** ($\lambda : Q \times \Sigma \to \Sigma$): for incoming carry $c_i \in Q$ and input bit $b_i \in \Sigma$, let $\Sigma_i = 3b_i + c_i \in \{0, 1, 2, 3, 4, 5\}$. Then:
  $$y_i = \lambda(c_i, b_i) = (3b_i + c_i) \bmod 2, \qquad c_{i+1} = \delta(c_i, b_i) = \left\lfloor \frac{3b_i + c_i}{2} \right\rfloor.$$

### 4.1 Complete Transition Table

| Incoming Carry $c_i$ | Input $b_i = 0 \implies (y_i, c_{i+1})$ | Input $b_i = 1 \implies (y_i, c_{i+1})$ |
|---|---|---|
| $c_i = 0$ | $(0, 0)$ | $(1, 1)$ |
| $c_i = 1$ (initial $+1$) | $(1, 0)$ | $(0, 2)$ |
| $c_i = 2$ | $(0, 1)$ | $(1, 2)$ |

### 4.2 Core Arithmetic Invariant

**Theorem 4.1 (`runBits_spec` & `runBits_correct`).** Let $\mathrm{bits}_d(n) = (b_0(n), \dots, b_{d-1}(n))$ denote the lowest $d$ bits of $n$ in LSB-first order, and let $\mathrm{runBits}(c, \mathrm{bits}_d(n)) = (Y_d, c_d)$ be the $d$-step execution of $\mathcal{M}$ starting from carry $c \in \{0, 1, 2\}$. **For all $d, n \in \mathbb{N}$ with $n < 2^d$** and $c \in \{0, 1, 2\}$:
$$Y_d = \mathrm{bits}_d(3n + c) \qquad \text{and} \qquad c_d = \left\lfloor \frac{3n + c}{2^d} \right\rfloor.$$
Specializing $c = q_0 = 1$ yields $\mathrm{runBits}(1, \mathrm{bits}_d(n)).1 = \mathrm{bits}_d(3n + 1)$ (when $n < 2^d$).

> **Remark (the bound hypothesis $n < 2^d$).** The final carry $c_d$ lies in $\{0, 1, 2\}$. So the statement $c_d = \lfloor (3n + c)/2^d \rfloor$ holds only when this floor value is $\le 2$ — i.e., when $3n + c < 3 \cdot 2^d$, which is guaranteed by $n < 2^d$. At the full-width specialization (§6, $d = \lfloor \log_2 n \rfloor + 3$), this hypothesis is discharged automatically because $n < 2^{\lfloor \log_2 n \rfloor + 1} \le 2^d$.

*Proof.* By induction on $d$. For $d = 0$, both sides are empty and $\lfloor (3n + c)/1 \rfloor = 3n + c$. For $d + 1$, writing $n = 2\lfloor n/2 \rfloor + b_0$ gives $3n + c = 2(3\lfloor n/2 \rfloor) + (3b_0 + c)$. Since $3b_0 + c = 2c_1 + y_0$ with $y_0 \in \{0, 1\}$, we obtain:
$$(3n + c) \bmod 2 = y_0 \qquad \text{and} \qquad \left\lfloor \frac{3n + c}{2} \right\rfloor = 3\left\lfloor \frac{n}{2} \right\rfloor + c_1.$$
Applying the induction hypothesis to $(\lfloor n/2 \rfloor, c_1)$ at width $d$ (note $\lfloor n/2 \rfloor < 2^d$ from $n < 2^{d+1}$) closes both equalities. ∎

---

## 5. Verified Local Boundary Witnesses

### 5.1 Witness 1: The $r = 21 \pmod{64}$ Recursive Handoff

For $n = 64W + 21$, the lowest 6 bits are $21 = 010101_2$ (LSB-first: $1, 0, 1, 0, 1, 0$). Tracing $\mathcal{M}$ from $c_0 = 1$:

| $i$ | Input $b_i$ | Incoming $c_i$ | $\Sigma_i = 3b_i + c_i$ | Output $y_i$ | Outgoing $c_{i+1}$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 4 | 0 | 2 |
| 1 | 0 | 2 | 2 | 0 | 1 |
| 2 | 1 | 1 | 4 | 0 | 2 |
| 3 | 0 | 2 | 2 | 0 | 1 |
| 4 | 1 | 1 | 4 | 0 | 2 |
| 5 | 0 | 2 | 2 | 0 | 1 |

**Corollary 5.1 (`r21_mod64_corollary`).** For every $W \in \mathbb{N}$, $\mathcal{M}$ emits 6 consecutive zero bits $(0, 0, 0, 0, 0, 0)$ on the low 6 bits of $64W + 21$ and enters bit 6 (the LSB of $W$) in state $c_6 = 1 = q_0$. Consequently:
$$3(64W + 21) + 1 = 64(3W + 1) \implies v_2(3(64W + 21) + 1) = 6 + v_2(3W + 1).$$

*Proof sketch (Lean).* The corollary is proved directly by computing $3(64W + 21) + 1 = 64(3W + 1)$ and reading off the low six bits of $64 \cdot m$ for arbitrary $m$. Since $64 \cdot m$ has six trailing zero bits (each of $64, 32, 16, 8, 4, 2$ is even and divides $64$), the low-6-bits list is all-false. The divisibility $\lfloor (3(64W + 21) + 1)/64 \rfloor = 3W + 1$ follows by exact cancellation. Note that this is **not** obtained by instantiating `runBits_spec` at $n = 64W + 21$ directly (since $n \ge 2^6$ fails the $n < 2^d$ hypothesis for $d = 6$ and $W \ge 1$); the Lean proof uses a direct multiplication/bit-manipulation argument instead. ∎

### 5.2 Witness 2: The $5 \pmod 8$ Contractive Pin

**Corollary 5.2 (`pin_5mod8`).** For every $n \in \mathbb{N}$ with $n \equiv 5 \pmod 8$, the low 3 bits are $(1, 0, 1)$ and $\mathcal{M}$ emits $(0, 0, 0)$:
$$n = 8m + 5 \implies 3n + 1 = 24m + 16 = 8(3m + 2) \implies s = v_2(3n + 1) \ge 3.$$
Accounting for the $3n + 1$ scaling ($\log_2 3 \approx 1.585$ bits), every $5 \pmod 8$ hit enforces a net binary bit-length drop of at least $3 - \log_2 3 \approx 1.415$ bits.

---

## 6. Full-Width Faithfulness & Iterated Pass Formulation

For any $n \ge 1$, let $W_{\text{full}}(n) = \lfloor \log_2 n \rfloor + 3$. Since $n < 2^{\lfloor \log_2 n \rfloor + 1} \le 2^{W_{\text{full}}(n)}$, the hypothesis $n < 2^d$ of Theorem 4.1 holds at $d = W_{\text{full}}(n)$.

By Theorem 4.1, running $\mathcal{M}$ over $\mathrm{bits}_{W_{\text{full}}(n)}(n)$ flushes the final carry to $c_{W_{\text{full}}(n)} = 0$ and outputs the complete binary expansion of $3n + 1$. Stripping the $s$ leading zero outputs yields the compressed Syracuse pass $\mathcal{P}(n) = (s, n')$ satisfying the **Faithfulness Identity** (`syracusePass_faithful`):
$$n' \cdot 2^s = 3n + 1.$$
Iterating $\mathcal{P}$ for $M$ passes accumulates total zero emissions $S = \sum_{j=0}^{M-1} s_j$. In transducer coordinates, the Collatz conjecture is equivalent to **Infinite-Horizon Zero-Emission Dominance** (`GlobalZeroEmissionDominance`):
$$\forall n \in \mathbb{N}_{\text{odd}},\; n > 1 \implies \exists M \ge 1 \text{ such that } 2^S > 3^M.$$

---

## 7. Complete Zero-Dependency Lean 4 Implementation

All definitions and theorems in §§2–§6 are verified in `collatz/CollatzTransducer.lean` (zero external Mathlib imports; `#print axioms` audit `[propext, Quot.sound]`). The main declarations:

- `step : Carry → Bool → Bool × Carry` — single-bit Mealy transition
- `bitsLSB : Nat → Nat → List Bool` — extract lowest $d$ bits
- `ofBitsLSB : List Bool → Nat` — reconstruct
- `runBits : Carry → List Bool → List Bool × Carry` — $d$-step execution
- `runBits_spec` — Theorem 4.1 (with `hn : n < 2 ^ d`)
- `runBits_correct` — corollary at initial carry $c_0 = 1$
- `r21_boundary_handoff`, `r21_mod64_corollary` — Corollary 5.1
- `pin_5mod8` — Corollary 5.2
- `mul_two_commutes_sigma` — Theorem 2.1
- `ofBitsLSB_bitsLSB`, `ofBitsLSB_stripTrailingZeros` — bit-list round-trip lemmas
- `hBound_discharge` — $3n + 1 < 2^{\log_2 n + 3}$ for $n \ge 1$
- `syracusePass_faithful` — Faithfulness Identity for all $n \ge 1$
- `iteratedPass`, `GlobalZeroEmissionDominance` — multi-pass formulation

---

## 8. Relation to Papers 01–06

- **Paper 01** (`01_BINARY_SHELL_HIERARCHY.md`) establishes the shell index $\mathrm{shell}(n)$. The hypercube projection $\pi_d$ is a different representation of the same data: `pi d n = (b_0, …, b_{d-1})` where $b_i = \lfloor n / 2^i \rfloor \bmod 2$. For $d = \mathrm{shell}(n)$, `ofBitsLSB (bitsLSB n d) = n % 2^d = n`.
- **Paper 02** (`02_SYRACUSE_ASYMMETRY_2ADIC.md`) uses the map $T(n)$. The transducer's `syracusePass` computes the same $T$ via bit-by-bit simulation (`syracusePass_faithful` shows $n' \cdot 2^s = 3n + 1$ so $n' = T(n)$).
- **Paper 03** (`03_FLATTENING_PROJECTION.md`) introduces $\Phi_K$ and $\sigma$. The transducer is a complementary "lift" — reconstructing the 2-DOF bit structure from the 1-DOF scalar.
- **Paper 04** (`04_GLOBAL_CONFINEMENT.md`) §3.2 states closure is *conditional* on the residual open condition. `GlobalZeroEmissionDominance` is the transducer-language restatement of that condition.
- **Papers 05–06** develop 2-adic cylinders, streak fuel, address locks. The transducer's 3-state Mealy implementation is the *algorithmic* counterpart — a bit-level machine that computes the same valuations that the 2-adic analysis handles algebraically.
- **Paper 07's other sections** (Peano dimensional collapse, mod-4 symmetry breaking, `r ≤ 3` contraction, W-window scaling) live in `07_DIMENSIONAL_CURVATURE_CLOSURE.md` if both are kept, or are here if this is the sole 07.

---

## 9. Verification Ledger

| Theorem | Lean 4 identifier | Module | Verification |
|---|---|---|---|
| Theorem 2.1 | `mul_two_commutes_sigma` | `CollatzTransducer.lean` | Kernel-verified (`[propext, Quot.sound]`) |
| Theorem 4.1 | `runBits_spec`, `runBits_correct` | `CollatzTransducer.lean` | Kernel-verified (`[propext, Quot.sound]`) |
| Cor 5.1 | `r21_mod64_corollary`, `r21_boundary_handoff` | `CollatzTransducer.lean` | Kernel-verified (`[propext, Quot.sound]`) |
| Cor 5.2 | `pin_5mod8` | `CollatzTransducer.lean` | Kernel-verified (`[propext, Quot.sound]`) |
| §6 | `syracusePass_faithful`, `ofBitsLSB_stripTrailingZeros` | `CollatzTransducer.lean` | Kernel-verified (`[propext, Quot.sound]`) |
| §6 | `GlobalZeroEmissionDominance` | `CollatzTransducer.lean` | Definition (no axiom) |

---

## 10. What This Paper Establishes

The hypercube projection (§2) and 3-state transducer (§4) give a **finite-automaton model** of the Syracuse step that is faithful to the arithmetic (`syracusePass_faithful`) and structurally exposes the local mod-4/mod-8/mod-64 witnesses (§5). The rephrasing of Collatz as `GlobalZeroEmissionDominance` (§6) is the same open problem in transducer language — no difficulty reduction, but the formulation is constructive, machine-verifiable, and phrased entirely in terms of an explicit finite automaton rather than an unquantified scalar recursion.

**What this does *not* claim:** it does not prove Collatz; `GlobalZeroEmissionDominance` is a `Prop` definition (unproved) in the Lean file. The 3-state transducer is a *simulator*, not a *solver* — faithfulness (Theorem 4.1) means it computes $T(n)$ correctly, not that $T$ terminates.
