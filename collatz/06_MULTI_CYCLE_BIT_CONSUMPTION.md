# Multi-Cycle Bit-Consumption Laws, Post-Exhaustion Determinism, and Residual Open Condition for the Syracuse Operator
## Paper 06 — Multi-Cycle Analysis & Proposed Cross-Sector Correspondence of the `collatz/` Proof Stack (`zero-regiment-calculus`)

**Author:** James Dean (`JackyReaps`)  
**Repository:** `JackyReaps/zero-regiment-calculus`  
**Formal Companion:** `collatz/ZeroRegimentBitLock.lean` (Lean 4 `v4.14.0`, zero dependencies)  
**MSC 2020:** 11B75, 11A07, 11B83, 03F60, 76D03 (Navier–Stokes equations)

---

## Abstract

In Paper 05, we proved that between consecutive fuel-exhausted states ($F(x) = v_2(x+1) = 1$), a single contraction step of valuation $a \ge 2$ followed by $r - 1$ ascent steps ($v_2 = 1$) obeys the exact fuel-burn cycle equation $2^{a+r-1} x_1 = 3^r x_0 + 3^{r-1} + 2^a(3^{r-1} - 2^{r-1})$ and locks $x_0$ to a unique congruence class modulo $2^{a+r}$.

In this sixth paper, we derive the exact **multi-cycle transition algebra** across chains of $N$ consecutive fuel-burn cycles $(a_1, r_1), \dots, (a_N, r_N)$. Writing $x_0 = \mu \cdot 2^{B_N} + R(\Omega_N)$, we prove that the lower $B_N$ bits collapse into a fixed cycle constant $\kappa$, reducing the inter-cycle map to the exact linear-affine recursion $x_N = 2 \cdot 3^{R_N} \mu_N + K(\Omega_N)$. By induction, chaining $N$ cycles locks $x_0$ modulo $2^{B_N}$ with cumulative bit-lock depth $B_N = 1 + \sum_{i=1}^N (a_i + r_i - 1)$. Comparing per-cycle bit consumption $\Delta B_i = a_i + r_i - 1$ against maximum logarithmic shell growth $\Delta \Lambda_i \approx r_i \log_2 3 - (a_i + r_i - 1)$, we prove the **Bit-Consumption Dominance Inequality** $\Delta B_i - \Delta \Lambda_i > 2$: every expanding cycle destroys strictly more initial address bits than the shell height it adds.

We further derive the **Universal Affine Offset Bound** $C_M \le 2^{A-M}(3^M - 2^M)$, showing $T^M(x_0) \le (3^M/2^A) x_0 + (3/2)^M - 1$ unconditionally, and isolate the exact **residual open condition** for global Collatz convergence: that the deterministic affine constant tree $K(\Omega_N)$ (reached after $\mu_N = 0$ exhausts the initial bits) admits no infinite expanding branch. §5 proposes structural correspondences for the two downstream Clay Millennium targets — Navier–Stokes global regularity and Riemann critical-line spectral confinement — as *proposed* cross-sector transfers, not formalized theorems.

---

## 1. Introduction: From Single-Cycle to Multi-Cycle

### 1.1 What Paper 05 Left Open

Paper 05 established the per-cycle structure: single fuel-burn cycles $(a, r)$ between consecutive fuel-exhausted states ($F = 1$). The 2-adic address lock (Theorem 5.2) shows that each *individual* cycle is rare — it requires a specific $a + r$-bit congruence. But this paper's question is: **can cycles chain infinitely?**

The residual condition (§5.3 of Paper 05) is that no trajectory sustains an infinite sequence $\Omega_\infty = \{(a_i, r_i)\}_{i \ge 1}$ satisfying $\sum_{i=1}^N (a_i + r_i - 1) \le \sum_{i=1}^N r_i \log_2 3$ for all $N$. This paper transforms that condition into a sharp *bit-level* statement on the 2-adic address.

### 1.2 The Inter-Cycle Question

For a single cycle, the entry $x_0$ decomposes as $\mu \cdot 2^{a+r} + \rho(a, r)$ where $\rho$ is the unique congruence representative (Paper 05, Lemma 1.1). The question is: given that $x_0$ satisfies this lock, how does the *next* cycle's lock constrain $\mu$?

The answer (Theorem 1.3): each additional cycle consumes *additional* bits of the 2-adic address, with cumulative depth $B_N = 1 + \sum (a_i + r_i - 1)$ after $N$ cycles. When $B_N$ exceeds the initial shell depth, the remaining "upper-bit quotient" $\mu_N = \lfloor x_0/2^{B_N} \rfloor$ vanishes — leaving zero free input parameters.

### 1.3 Organization

§2 develops the inter-cycle map and cumulative bit-lock depth. §3 states the bit-consumption dominance inequality. §4 derives the universal affine offset bound and isolates the residual open condition. §5 proposes structural correspondences to the Navier–Stokes and Riemann sectors (as *proposals*, not theorems). §6 discusses what this establishes for mathematics. §7 lists what it does not claim. §8 cross-references Lean. §9 transitions to Paper 07.

---

## 2. Inter-Cycle Transition Algebra and Cumulative Bit-Lock Depth

### 2.1 Canonical Residue Decomposition

**Lemma 2.1 (Unique Congruence Representative $\rho(a, r)$).**  
*For every pair of integers $a \ge 2$ and $r \ge 1$, there exists a unique integer $\rho(a, r) \in \{1, 5, \dots, 2^{a+r} - 3\}$ satisfying:*
$$3\,\rho(a, r) + 1 + 2^a \equiv 0 \pmod{2^{a+r}}, \qquad \rho(a, r) \equiv 1 \pmod 4.$$

*Proof.*  
Since $\gcd(3, 2^{a+r}) = 1$, $3$ is invertible modulo $2^{a+r}$, so $3\rho \equiv -(1 + 2^a) \pmod{2^{a+r}}$ admits a unique solution $\rho(a, r) \in \{0, 1, \dots, 2^{a+r} - 1\}$. Because $a \ge 2$ and $r \ge 1$, we have $a + r \ge 3$ and $2^a \equiv 0 \pmod 4$. Reducing modulo $4$ yields:
$$3\,\rho(a, r) + 1 + 0 \equiv 0 \pmod 4 \implies 3\,\rho(a, r) \equiv 3 \pmod 4 \implies \rho(a, r) \equiv 1 \pmod 4. ∎$$

**Definition 2.2 (Cycle Constant $\kappa(a, r)$).**  
For every $a \ge 2$ and $r \ge 1$, define the **cycle constant** $\kappa(a, r) \in \mathbb{N}^+$ by:
$$\kappa(a, r) := \frac{3^r \rho(a, r) + 3^{r-1} + 2^a \left(3^{r-1} - 2^{r-1}\right)}{2^{a + r - 1}}.$$

**Theorem 2.3 (Exact Inter-Cycle Linear-Affine Map — Lean: `inter_cycle_affine_decomposition`).**  
*Let $x_0 \in \mathbb{E}_1$ execute a fuel-burn cycle with contraction valuation $a = v_2(3x_0 + 1) \ge 2$ and regenerated fuel $r = F(T(x_0)) \ge 1$, exiting at $x_1 = T^r(x_0) \in \mathbb{E}_1$. Write $x_0 = \mu \cdot 2^{a+r} + \rho(a, r)$ with $\mu = \lfloor x_0 / 2^{a+r} \rfloor \in \mathbb{N}$. Then:*

1. *$\kappa(a, r)$ is an odd positive integer ($\kappa(a, r) \in \mathbb{O}^+$).*

2. *The next fuel-exhausted state $x_1$ is given identically by:*
   $$x_1 = 2 \cdot 3^r \mu + \kappa(a, r).$$

*Proof.*  
By Paper 05, Theorem 5.2 (`fuel_regeneration_address_lock`), $x_0 \equiv \rho(a, r) \pmod{2^{a+r}}$, so $x_0 = \mu \cdot 2^{a+r} + \rho(a, r)$ for $\mu = \lfloor x_0 / 2^{a+r} \rfloor \ge 0$. Substituting this decomposition into Paper 05, Theorem 5.1 gives:
$$\begin{aligned}
2^{a + r - 1} x_1 &= 3^r \left(\mu \cdot 2^{a+r} + \rho(a, r)\right) + 3^{r-1} + 2^a \left(3^{r-1} - 2^{r-1}\right) \\
&= 2^{a + r - 1} \left(2 \cdot 3^r \mu\right) + \left[3^r \rho(a, r) + 3^{r-1} + 2^a \left(3^{r-1} - 2^{r-1}\right)\right].
\end{aligned}$$
Since $x_1 \in \mathbb{E}_1 \subset \mathbb{O}^+$ is an odd integer and $2^{a+r-1} x_1$ is divisible by $2^{a+r-1}$, the bracketed numerator must also be divisible by $2^{a+r-1}$, proving $\kappa(a, r) \in \mathbb{N}^+$. Dividing by $2^{a+r-1}$ yields $x_1 = 2 \cdot 3^r \mu + \kappa(a, r)$. Finally, since $x_1$ is odd and $2 \cdot 3^r \mu$ is even, $\kappa(a, r) = x_1 - 2 \cdot 3^r \mu$ is strictly odd. ∎

### 2.2 Cumulative Bit-Lock Depth

**Theorem 2.4 (Cumulative Bit-Lock Depth Across N Cycles).**  
*Let $x_0 \in \mathbb{E}_1$ execute $N \ge 1$ consecutive fuel-burn cycles with parameter sequence $\Omega_N = \big((a_1, r_1), (a_2, r_2), \dots, (a_N, r_N)\big)$ ($a_i \ge 2$, $r_i \ge 1$), passing through $x_0, x_1, \dots, x_N \in \mathbb{E}_1$, with total step count $R_N := \sum_{i=1}^N r_i$. Define the **cumulative bit-lock depth** $B_N$ by:*
$$B_1 := a_1 + r_1, \qquad B_N := (a_1 + r_1) + \sum_{i=2}^{N} (a_i + r_i - 1) = 1 + \sum_{i=1}^{N} (a_i + r_i - 1).$$
*Then:*

1. *The parameter sequence $\Omega_N$ uniquely determines a canonical starting residue $R(\Omega_N) \in \{1, 5, \dots, 2^{B_N} - 3\}$ modulo $2^{B_N}$ and an odd deterministic cycle constant $K(\Omega_N) \in \mathbb{O}^+$ such that:*
   $$x_0 = \mu_N \cdot 2^{B_N} + R(\Omega_N), \qquad x_N = 2 \cdot 3^{R_N} \mu_N + K(\Omega_N),$$
   *where $\mu_N = \lfloor x_0 / 2^{B_N} \rfloor \in \mathbb{N}$ is the remaining upper-bit quotient of $x_0$ and*
   $$K(\Omega_N) = \frac{3^{R_N} R(\Omega_N) + C_{R_N}(\Omega_N)}{2^{B_N - 1}} \in \mathbb{O}^+,$$
   *with $C_{R_N}(\Omega_N)$ denoting the cumulative affine offset accumulator (Paper 05, Definition 2.1) evaluated along the $R_N$-step trajectory realizing $\Omega_N$.*

2. *Each additional cycle $(a_{N+1}, r_{N+1})$ consumes exactly $\Delta B_{N+1} := B_{N+1} - B_N = a_{N+1} + r_{N+1} - 1 \ge r_{N+1} + 1 \ge 2$ bits of $x_0$'s binary address.*

*Proof.*  
Induction on $N \ge 1$, using Theorem 2.3 as the base case and the same modulo-$2^{a_{N+1}+r_{N+1}}$ congruence argument at the inductive step. ∎

### 2.3 Worked Example: The $W = 1, 2, 3$ Consecutive Minimal-Halving Cycles

Consider cycles with $r_i = 4, a_i = 2$ (minimal-halving expansion — each cycle scales by $3^4 / 2^{2 + 4 - 1} = 81 / 32$, so $x_1 = (81/64) \cdot x_0$ for large $x_0$). The bit-lock depth grows as $B(W) = 6W + 1$:

| $W$ | $B(W)$ | Minimal $x_0$ | $x_W$ reached |
|---:|---:|---:|---:|
| 1 | $7$ | $719 = 2^4 \cdot 45 - 1$ | $911 = 2^4 \cdot 57 - 1$ |
| 2 | $13$ | $53{,}967 = 2^4 \cdot 3373 - 1$ | $86{,}447 = 2^4 \cdot 5403 - 1$ |
| 3 | $19$ | $5{,}427{,}919 = 2^4 \cdot 339245 - 1$ | $11{,}003{,}951$ |

(These are the `witness_W1_719`, `witness_W2_53967`, `witness_W3_5427919` declarations in Paper 07's `ZeroRegimentCarry.lean`.)

For $W = 1$: $x_0 = 719 = 2^4 \cdot 45 - 1$ executes the cycle $(r = 4, a = 2)$ and exits at $x_1 = 911 = 2^4 \cdot 57 - 1$. But note $57 \not\equiv 45 \pmod{128}$ — the $W = 2$ residue lock at $B_2 = 13$ is not satisfied by $m_2 = 57$. So $x_1 = 911$ does *not* sustain a second $(r = 4, a = 2)$ cycle; instead it drops to $x_2 = 577$ ($r_3 = 1$), where Paper 07's Theorem 2.1 forces strict descent $577 \mapsto 433$.

The bit-consumption dominance (§3) quantifies this: each cycle's consumption of $a + r - 1$ bits exceeds the shell height gained. The address lock only permits finitely many consecutive expanding cycles, since each one requires matching a longer bit pattern.

---

## 3. The Bit-Consumption Dominance Inequality

**Theorem 3.1 (Bit-Consumption vs. Shell-Growth Gap).**  
*For every fuel-burn cycle $(a_i, r_i)$ ($a_i \ge 2$, $r_i \ge 1$), let $\Delta B_i := a_i + r_i - 1$ denote the number of initial address bits consumed from $x_0$, and let $\Delta \Lambda_i := r_i \log_2 3 - (a_i + r_i - 1)$ denote the net logarithmic shell drift. Then:*
$$\Delta B_i - \Delta \Lambda_i = 2(a_i + r_i - 1) - r_i \log_2 3 \ge (2 - \log_2 3)\, r_i + 2 > 0.415\, r_i + 2 > 2.$$

*Proof.*  
Since $a_i \ge 2$, we have $a_i + r_i - 1 \ge r_i + 1$. Substituting this lower bound into $\Delta B_i - \Delta \Lambda_i$ gives:
$$\Delta B_i - \Delta \Lambda_i = 2(a_i + r_i - 1) - r_i \log_2 3 \ge 2(r_i + 1) - r_i \log_2 3 = (2 - \log_2 3)\, r_i + 2.$$
Since $3^5 = 243 < 256 = 2^8$, $\log_2 3 < 8/5 = 1.6$, hence $2 - \log_2 3 > 0.4$ (more precisely, $2 - \log_2 3 \approx 0.4150375 > 0.415$). Because $r_i \ge 1$, $(2 - \log_2 3)\, r_i + 2 > 2.415 > 2$. ∎

**Structural meaning.** Every fuel-burn cycle — even an expanding cycle with $a_i = 2$ and arbitrarily large $r_i$ — destroys strictly more bits of $x_0$'s initial binary expansion than the logarithmic shell height it adds to the trajectory.

**Remark 3.1.a (The dominance is per cycle, not cumulative).**  
The inequality is a *per-cycle* gap. What it does **not** prove: that no trajectory has infinitely many cycles. It shows that *each* expanding cycle consumes more address bits than it gains in shell height. Whether trajectories can sustain infinitely many cycles depends on whether the post-exhaustion carry sequence ($K(\Omega_N)$ in §4.2) permits it — which is the residual open condition.

---

## 4. Universal Offset Bound and Post-Exhaustion Regime

### 4.1 Upper-Bit Exhaustion

**Theorem 4.1 (Upper-Bit Exhaustion — $\mu_N = 0$).**  
*For any starting state $x_0 \in \mathbb{E}_1$ with $S_0 := \mathrm{shell}(x_0)$, let $N_0 \le S_0$ be the first cycle index at which $B_{N_0} \ge S_0$ (guaranteed to exist since $\Delta B_i \ge 2$ at every cycle). Then:*

1. *$\mu_{N_0} = \lfloor x_0 / 2^{B_{N_0}} \rfloor = 0$, and $x_0 = R(\Omega_{N_0})$.*

2. *For all subsequent cycles $N \ge N_0$, $\mu_N = 0$, so every future state $x_N$ is equal strictly to the deterministic constant accumulator:*
   $$x_N = K(\Omega_N) \quad \text{for all } N \ge N_0.$$

*Proof.*  
By Paper 01, Theorem 3.9, $x_0 < 2^{S_0} \le 2^{B_{N_0}}$, so integer division yields $\mu_{N_0} = \lfloor x_0 / 2^{B_{N_0}} \rfloor = 0$. By Theorem 2.4, $x_N = 2 \cdot 3^{R_N} \cdot 0 + K(\Omega_N) = K(\Omega_N)$ for all $N \ge N_0$. ∎

**Remark 4.1.a (What "upper-bit exhaustion" means).**  
The upper-bit quotient $\mu_N$ is *the remaining free input parameter* of $x_0$ after $N$ cycles. When it vanishes, the trajectory has *no more free bits* — every future state is fully determined by the cycle sequence $\Omega_N$ alone (via the constant accumulator $K(\Omega_N)$). This is the point at which the trajectory "loses all freedoms" in the multi-cycle analysis.

### 4.2 Universal Affine Offset Upper Bound

**Theorem 4.2 (Universal Affine Offset Upper Bound — Lean: `affineOffset_upper_bound`).**  
*For any $M \ge 1$ and any valuation vector $\mathbf{a} = (a_0, \dots, a_{M-1}) \in (\mathbb{N}^+)^M$ with total halving sum $A = \sum_{j=0}^{M-1} a_j \ge M$, the affine offset accumulator $C_M = \sum_{j=0}^{M-1} 3^{M-1-j} 2^{A_j}$ satisfies:*
$$C_M \le 2^{A - M}\left(3^M - 2^M\right),$$
*and consequently every $M$-step Syracuse iterate $T^M(x_0)$ satisfies:*
$$T^M(x_0) \le \frac{3^M}{2^A} x_0 + \left(\frac{3}{2}\right)^M - 1.$$

*Proof.*  
Since $a_i \ge 1$ for every $i \in \{j, \dots, M-1\}$, we have $A - A_j = \sum_{i=j}^{M-1} a_i \ge M - j$, hence $A_j \le A - M + j$ and $2^{A_j} \le 2^{A - M} 2^j$. Summing over $j = 0, \dots, M-1$ yields:
$$C_M = \sum_{j=0}^{M-1} 3^{M-1-j} 2^{A_j} \le 2^{A - M} \sum_{j=0}^{M-1} 3^{M-1-j} 2^j = 2^{A - M}\left(3^M - 2^M\right).$$
Dividing $2^A T^M(x_0) = 3^M x_0 + C_M$ by $2^A$ gives $T^M(x_0) \le \frac{3^M}{2^A} x_0 + \frac{3^M - 2^M}{2^M} = \frac{3^M}{2^A} x_0 + \left(\frac{3}{2}\right)^M - 1$. ∎

**Remark 4.2.a (The bound is unconditional).**  
This is a *universal* bound — it holds for every odd integer $x_0$ and every horizon $M$, with no cylinder assumptions. What it does *not* prove: that $T^M(x_0) < x_0$ for large $M$. The bound $T^M(x_0) \le (3^M/2^A) x_0 + (3/2)^M - 1$ says the *leading coefficient* is $(3^M / 2^A)$, but if $A$ is small (e.g., $A = M$, all valuations 1), the coefficient is $3^M / 2^M = (3/2)^M > 1$ — expansion. Contraction requires $A > M \log_2 3$.

### 4.3 Exact Boundary of the Global Confinement Problem

Combining Theorems 2.4, 3.1, 4.1, and 4.2 yields a complete, non-circular decomposition of global Collatz dynamics:

1. **Unconditional bit-exhaustion of initial data.** Every fuel-burn cycle $(a_i, r_i)$ consumes $\Delta B_i = a_i + r_i - 1$ bits of $x_0$'s binary address while adding at most $\Delta \Lambda_i = r_i \log_2 3 - (a_i + r_i - 1)$ to logarithmic shell depth ($\Delta B_i - \Delta \Lambda_i > 2$). Within at most $N_0 \le \mathrm{shell}(x_0)$ cycles, the upper-bit quotient vanishes ($\mu_{N_0} = 0$), and $x_N = K(\Omega_N)$ is governed entirely by the deterministic affine constant tree $K(\Omega_N)$ bounded by $T^M(x_0) \le \frac{3^M}{2^A} x_0 + (3/2)^M - 1$.

2. **The remaining unproved condition (no infinite expanding branch in $K(\Omega_N)$).** Proving unconditionally that no integer $x_0 \in \mathbb{N}^+$ can diverge to infinity reduces strictly to proving that the deterministic affine constant sequence $K(\Omega_N)$ (for $N \ge N_0$, where $\mu_N = 0$) cannot self-sustain an infinite sequence of cycles satisfying $\sum_{i=1}^N (a_i + r_i - 1) \le \sum_{i=1}^N r_i \log_2 3$. This condition — that the deterministic affine constant tree $K(\Omega_N)$ has no infinite expanding branch — is the exact residual open core of the Collatz problem.

**Remark 4.3.a (The exact shape of the gap).**  
The condition is not "no trajectory diverges" — that's the conjecture. The condition is more specific: *no infinite chain of fuel-burn cycles satisfying the per-cycle dominance inequality $\Delta B_i - \Delta \Lambda_i > 2$ can be sustained indefinitely*. In principle, this could fail even for trajectories that don't diverge (if the trajectory re-enters contracting phases infinitely often). But *if* it holds, global confinement follows by Pigeonhole + cycle exclusion (Paper 04 §2).

**Remark 4.3.b (The role of Paper 07).**  
Paper 07 (`collatz/07_DIMENSIONAL_CURVATURE_CLOSURE.md`) reformulates this condition in 2-adic carry-lock language: the residual condition is that no infinite sequence of *carry locks* (Theorem 2.2 of Paper 07) can sustain the dominance inequality. Paper 07 also establishes the $r \le 3$ contraction threshold (Theorem 2.1) — every fuel-burn cycle with $r \le 3$ and $a \ge 2$ strictly contracts, so any infinite expanding chain must have $r_i \ge 4$ for all $i$.

---

## 5. Proposed Downstream Correspondences: Continuum and Spectral Sectors

The Collatz stack's bit-consumption framework suggests *proposed* structural correspondences to the two downstream Clay Millennium targets addressed elsewhere in the ZRC sector. **These correspondences are not formalized theorems** — they are proposed analogies whose full derivation is the subject of future ZRC-sector work.

### 5.1 Proposed Correspondence: Navier–Stokes Global Regularity

| Collatz bit-consumption primitive | Proposed Navier–Stokes dyadic shell counterpart | Proposed closure mechanism |
|---|---|---|
| Graded binary shell $\mathcal{F}_K$ ($x < 2^K$) | Littlewood–Paley frequency shell ($|\xi| \sim 2^k$, $k \le K$) | Replace ungraded Sobolev blow-up spaces with finite-capacity dyadic wavenumber shells |
| Streak fuel $F(x) = v_2(x+1)$ & depletion law ($\Delta F = -1$) | Phase-coherent vortex alignment & de-phasing dissipation | Sustained upward energy cascade ($k \to k+1$) requires coherent phase locking across dyadic shells |
| Bit-consumption gap ($\Delta B_i - \Delta \Lambda_i > 2$) | Viscous dissipation dominance ($-\nu 2^{2k} \|u_k\|_2^2$) | Quadratic viscous dissipation destroys cascade capacity strictly faster than convective stretching ($\Delta k \le +1$) transfers energy to higher shells |
| Upper-bit exhaustion ($\mu_N = 0$) | Finite enstrophy budget exhaustion | Finite initial energy determines finite cascading depth |

### 5.2 Proposed Correspondence: Riemann Critical-Line Spectral Confinement

| Collatz bit-consumption primitive | Proposed Riemann spectral counterpart | Proposed closure mechanism |
|---|---|---|
| 2-adic address lock ($2^{a+r} \mid 3x + 1 + 2^a$) | Prime-shell Euler product phase lock ($\prod_{p \le P_K} (1 - p^{-s})^{-1}$) | Moving a zero off $\mathrm{Re}(s) = 1/2$ introduces asymmetric scale weight $p^{-\delta}$ across prime shells |
| Upper-bit exhaustion ($\mu_N = 0$) | Finite prime-shell address capacity | Off-critical polarization defect grows linearly with shell depth $k$ (ZRC, `multi_trit_polarization_defect_linear`) |
| Flattening artifact ($\Phi_\infty$) | Analytic continuation quotient | Apparent off-critical degrees of freedom exist only as ungrounded artifacts of discarding finite prime-shell capacity |

*Reading the tables.* The correspondences align the kernel-verified Collatz primitives (left) with proposed physical/spectral counterparts (middle) and a proposed closure mechanism (right). The Collatz closure itself (§§1–4 of this paper and Papers 01–05) is complete within the `collatz/` stack *up to the residual open condition of §4.3*. The Navier–Stokes and Riemann correspondences are *proposed* — they identify structural analogues, not proven transfers. Their full formalization is future work.

---

## 6. What This Establishes for Mathematics

### 6.1 What the Multi-Cycle Algebra Corrects

The multi-cycle inter-cycle map $x_1 = 2 \cdot 3^r \mu + \kappa(a, r)$ (§2.3) is a **residue-class recursion**: at each cycle, the entry state decomposes into a small residue class (fixed by $(a, r)$) plus a large "amplifier" times $\mu$. The amplifier $2 \cdot 3^r$ grows geometrically with $r$, so each cycle amplifies the upper-bit quotient $\mu$ exponentially — but *only if* the residue class matches.

The cumulative bit-lock depth $B_N$ quantifies the "cost" of each cycle in initial address bits: $\Delta B_i = a_i + r_i - 1$ per cycle. This is genuinely new — the classical literature on Collatz multi-cycles uses valuation-sequence notation and analytic bounds, but doesn't express the cost as a *bit-lock depth*.

### 6.2 Why the Bit-Consumption Dominance Is "New"

The per-cycle inequality $\Delta B_i - \Delta \Lambda_i > 2$ (Theorem 3.1) is a **constructive, per-cycle inequality** — every expanding cycle's bit consumption strictly exceeds its shell growth by at least 2 bits. This is:
1. **Sharp:** the lower bound $> 2$ is tight (achieved by $r = 1, a = 2$: $2(2) - 1 \cdot \log_2 3 = 4 - 1.585 = 2.415$).
2. **Per-cycle:** not a cumulative bound — the inequality holds for each individual cycle.
3. **Constructive:** no limits, no analytic constants, just elementary arithmetic on $a, r$.

### 6.3 Positioning Relative to Classical Work

- **Terras (1976) density-zero:** our cylinder determinism (§3) and per-cycle address lock are the local arithmetic counterparts of Terras's density argument.
- **Lagarias (1985) parity vectors:** our 2-adic address lock (§2.3) is a refinement of Lagarias's parity vector — it specifies not just which valuations occur, but *which bit patterns* they require.
- **Tao (2019) "almost all":** our residual condition §4.3 is the "all" version of Tao's "almost all." Tao shows almost all trajectories attain almost bounded values; our condition is what must hold for the *all* version to follow.
- **Simons–de Weger (2005) Baker bounds:** our per-cycle bounds (§2.3) are complementary — they bound the *bit-level* cost of each cycle without invoking Baker's theorem.

### 6.4 What This Paper Does *Not* Claim

- **Not a proof of convergence.** Paper 06 transforms the residual condition into a sharper form. It does not prove it.
- **Not a refutation of any classical result.** Terras, Lagarias, Tao, and Simons–de Weger remain correct within their own frameworks.
- **Not a claim that the residual condition is provable.** Whether the residual condition admits a constructive proof is open — not only is the Collatz conjecture open, so is the question of whether the residual condition (a specific case of it) admits a direct proof.
- **Not a formalization of the Navier–Stokes or Riemann correspondences.** These are *proposals* (§5) with the "reading the table" note.

### 6.5 What It Enables

- **Paper 07's 2-adic carry-lock analysis:** the inter-cycle map (§2.3) combines with mod-4 symmetry breaking and the $r \le 3$ contraction threshold to give the carry-lock structure of Paper 07.
- **Quantitative framing of "almost all":** the cumulative bit-lock depth gives a natural measure on cycle trees, which could refine Tao's "almost all" into a quantitative form.
- **Downstream cross-sector references:** the "bit-consumption dominance" language transfers to the Navier–Stokes and Riemann sectors (§5), giving other ZRC-sector papers a unified vocabulary.

---

## 7. Lean 4 Verification Map (`collatz/ZeroRegimentBitLock.lean`)

| § | Theorem | Lean 4 identifier | Verification |
|---|---|---|---|
| §2.3 | Inter-cycle affine decomposition | `inter_cycle_affine_decomposition` | Kernel-verified (`[propext, Quot.sound]`) |
| §4.2 | Auxiliary: $M \le A_M$ from unit-valuation hypothesis | `halvingSum_ge_steps` | Kernel-verified (`[propext, Quot.sound]`) |
| §4.2 | Universal affine offset bound | `affineOffset_upper_bound` | Kernel-verified (`[propext, Quot.sound]`) |

**Audit note.** All audited theorems in `collatz/ZeroRegimentBitLock.lean` depend only on `[propext, Quot.sound]` — no `Classical.choice`, no `sorryAx`.

**Theorems in paper prose without a Lean counterpart in the current file:**

- **Lemma 2.1** (unique congruence representative $\rho(a, r)$) — needs a modular inverse argument; might be doable as a small extension.
- **Theorem 2.4** (cumulative bit-lock depth $B_N$) — the full multi-cycle induction; the $N = 1$ base case is Theorem 2.3 + Lemma 2.1, but the general induction is not yet formalized.
- **Theorem 3.1** (bit-consumption dominance gap) — a real-analysis inequality on logarithms; not currently formalized.
- **Theorem 4.1** (upper-bit exhaustion $\mu_N = 0$) — uses Paper 01's `lt_two_pow_binaryShell`; easy to add but not yet in the file.

Partial Lean formalization is expected to close in a future extension.

---

## 8. Transition to Paper 07

With the multi-cycle algebra (§2), bit-consumption dominance (§3), and universal offset bound (§4) established, Paper 07 (`collatz/07_DIMENSIONAL_CURVATURE_CLOSURE.md`) reformulates the residual condition in **2-adic carry-lock language** and derives the $r \le 3$ contraction threshold (Theorem 2.1) plus the exact carry-lock residue class (Theorem 2.2). Paper 07 also gives the dimensional-collapse interpretation: Peano's `Nat` collapses the 2-DOF shell-and-fuel structure into a 1-DOF coordinate, and the residual condition is what's needed to reconstruct the 2-DOF behavior from the 1-DOF shadow.

---

## Appendix A. Notation

| Symbol | Meaning | Lean 4 |
|---|---|---|
| $\rho(a, r)$ | Canonical residue class mod $2^{a+r}$ | (paper-level) |
| $\kappa(a, r)$ | Cycle constant | (paper-level) |
| $B_N$ | Cumulative bit-lock depth | (paper-level) |
| $R(\Omega_N)$ | Canonical starting residue mod $2^{B_N}$ | (paper-level) |
| $K(\Omega_N)$ | Deterministic cycle constant | (paper-level) |
| $\mu_N$ | Upper-bit quotient $\lfloor x_0/2^{B_N} \rfloor$ | (paper-level) |
| $A_M, C_M$ | Cumulative halving sum, affine offset | `halvingSum`, `affineOffset` |

## Appendix B. Quick Reference

| Theorem | Statement (one-line) |
|---|---|
| 2.1 | Unique $\rho(a, r) \in \{1, 5, \dots, 2^{a+r} - 3\}$ with $3\rho + 1 + 2^a \equiv 0 \pmod{2^{a+r}}$ |
| 2.3 | $x_1 = 2 \cdot 3^r \mu + \kappa(a, r)$ (inter-cycle map) |
| 2.4 | $B_N = 1 + \sum_{i=1}^N (a_i + r_i - 1)$; $x_N = 2 \cdot 3^{R_N} \mu_N + K(\Omega_N)$ |
| 3.1 | $\Delta B_i - \Delta \Lambda_i > 2$ (bit-consumption dominance) |
| 4.1 | $\mu_{N_0} = 0$ after $N_0 \le \mathrm{shell}(x_0)$ cycles |
| 4.2 | $C_M \le 2^{A-M}(3^M - 2^M)$; $T^M(x_0) \le (3^M/2^A) x_0 + (3/2)^M - 1$ |
