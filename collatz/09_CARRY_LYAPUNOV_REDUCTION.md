# Active Bit-Width Registers, Exact (3/2)^k Spine Exhaustion, 4-Section Outer Cascade Routing, and the Carry-Buffer Lyapunov Glide
## Paper 09 — Active-Width Lyapunov Reduction & 3-Block Carry Synchronization of the `collatz/` Proof Stack

**Paper 09 — Active-Width Lyapunov Reduction & 3-Block Carry Synchronization (zero-regiment-calculus)**
**Author:** James Dean (JackyReaps)
**Repository:** JackyReaps/zero-regiment-calculus
**Formal Companions:** `collatz/CollatzTransducer.lean` (Paper 08), `collatz/ZeroRegimentLyapunov.lean` (Lean 4 v4.14.0, zero dependencies, zero sorryAx)

---

## Abstract

In Paper 08 (`08_HYPERCUBE_TRANSDUCER.md`), we decoupled the lossy 1-dimensional Syracuse map $T(n) = (3n+1)/2^{v_2(3n+1)}$ into a 2-degree-of-freedom sequential system governed by the 3-state LSB-first carry transducer $\mathcal{M}$ (`syracusePass_faithful`) and proved that when padded to full flush width $W_{\mathrm{full}}(n) = \lfloor \log_2 n \rfloor + 3$, the boundary carry always terminates at zero (`fullWidth_flushes_carry`).

In this ninth paper, we shift the carry boundary inward to the active bit-width $L(n) = \lfloor \log_2 n \rfloor + 1$ (identical to `binaryShell` in Paper 01) to track real-time MSB carry overflow across iterated passes:

1. **Active-Width Carry Register (`activeCarryDebt`):** We prove that at the active bit boundary $L(n)$, the outgoing carry register satisfies $c_{\mathrm{act}}(n) = \lfloor (3n+1)/2^{L(n)} \rfloor \in \{0, 1, 2\}$, yielding the single-step bit-width ceiling $L(T(n)) + s \le L(n) + 2$ (`activeWidth_step_bound`).

2. **4-Section Outer Cascade & Exact Spine Exhaustion:** Partitioning $\mathbb{N}_{\mathrm{odd}}$ modulo 8 into four functional cascade sectors—Active Climb ($7 \pmod 8$), Exit Pivot ($3 \pmod 8$), Shallow Drain ($1 \pmod 8$), and Deep Pinning Sink ($5 \pmod 8$)—we prove in Lean 4 that every climb on $7 \pmod 8$ strictly depletes trailing 1-bits by one unit per step (`alpha_deplete`), exits unconditionally onto $3 \pmod 8$ after $k = \alpha(n) - 2$ steps (`bounded_7mod8_run`), and routes on the next step strictly into $\{1, 5\} \pmod 8$ (`exit_3mod8_to_pin`).

3. **Exact $(3/2)^k$ Spine Identity & Integer Lyapunov Glide ($\Phi_5$):** Replacing the coarse $+k$ single-step bit-width sum with the exact algebraic identity $2^k(T^k(n) + 1) = 3^k(n + 1)$ (`spine_exact_identity`) and the rational power bound $3^k \le 2^{\lfloor (8k+4)/5 \rfloor}$, we define the integer-scaled carry-buffer Lyapunov potential
$$\Phi_5(n) = 5\,L(n) + 3\,(\alpha(n)-1)$$
and prove that $\Phi_5$ absorbs the entire $+k\log_2(3/2) \approx +0.585k$ spine climb without unbounded growth (`spine_glide_bound`: $\Phi_5(T^k(n)) \le \Phi_5(n) + 5$).

4. **3-Block Search Window (`ThreeBlockLyapunovDescent`):** Because a single $5 \pmod 8$ hit drains $\ge 5(3 - \log_2 3) \approx 7.075$ units of $\Phi_5$ while a single expansion step adds $\approx 2.925$ units, at most $\lfloor 1.415 / 0.585 \rfloor = 2$ unrefueled expansion blocks can occur before a forced dissipative reset on Block 3. We isolate `ThreeBlockLyapunovDescent`—proving that pin resets cannot refuel $\alpha_{\mathrm{new}} \ge 4$ faster than $5s$ drains $L(n)$—as the exact external target for Paper 10.

---

## 1. Active Bit-Width & Carry-Buffer Register

While padding an input bit-string to $W_{\mathrm{full}}(n) = \lfloor \log_2 n \rfloor + 3$ forces the final transducer state to $c = 0$ (`fullWidth_flushes_carry`), evaluating $\mathcal{M}$ at the exact most-significant bit of $n$ captures the live overflow register driving shell expansion.

### 1.1 Definitions

- **Active Bit-Width ($L : \mathbb{N} \to \mathbb{N}$):** For $n \ge 1$, define the active bit-length:
$$L(n) = \lfloor \log_2 n \rfloor + 1$$
so that $2^{L(n)-1} \le n < 2^{L(n)}$ (matching `binaryShell` from Paper 01).

- **Active Carry Register ($c_{\mathrm{act}} : \mathbb{N} \to \{0, 1, 2\}$):** Run $\mathcal{M}$ over the lowest $L(n)$ bits of $n$ starting from $q_0 = 1$:
$$c_{\mathrm{act}}(n) = \mathrm{runBits}(1,\, \mathrm{bits}_{L(n)}(n)).2$$

### 1.2 Active-Width Recurrence

**Theorem 1.1** (`activeCarryDebt_spec`, `activeCarryDebt_lt_three`, & `activeWidth_step_bound`).

For every $n \ge 1$ and compressed Syracuse transition $n' \cdot 2^s = 3n + 1$ ($n' \ge 1$, $s \ge 1$):

1. The active carry register satisfies $c_{\mathrm{act}}(n) = \lfloor (3n + 1)/2^{L(n)} \rfloor \in \{0, 1, 2\}$.
2. The active bit-width obeys the exact step ceiling:
$$L(n') + s \le L(n) + 2.$$

*Proof.* By Paper 08 Theorem 4.1 (`runBits_spec`), $c_{\mathrm{act}}(n) = \lfloor (3n + 1)/2^{L(n)} \rfloor$. Since $n < 2^{L(n)}$ and $n \ge 1$, we have $3n + 1 < 3 \cdot 2^{L(n)}$, bounding $c_{\mathrm{act}}(n) \le 2$. Furthermore, $3n + 1 \le 4n < 2^{L(n) + 2}$, while $2^{L(n') - 1 + s} \le n' \cdot 2^s = 3n + 1 < 2^{L(n) + 2}$. Monotonicity of $x \mapsto 2^x$ gives $(L(n') - 1) + s < L(n) + 2$, hence $L(n') + s \le L(n) + 2$. $\blacksquare$

---

## 2. The 4-Section Outer Cascade & Spine Exhaustion

At galactic bit-widths ($L(n) \gg 64$), odd trajectories partition into four functional sectors modulo 8 corresponding to the outer cascade reduction of Zero-Regiment Calculus:

| Cascade Section | Residue ($\mod 8$) | $\alpha(n) = v_2(n+1)$ | $s = v_2(3n+1)$ | Structural Role |
|:---|:---:|:---:|:---:|:---|
| I: Active Climb | $7$ | $\ge 3$ | $1$ | Spends fuel ($\Delta\alpha = -1$) |
| II: Exit Pivot | $3$ | $= 2$ | $1$ | Terminal gate of spine |
| III: Shallow Drain | $1$ | $= 1$ | $\ge 2$ | $\Delta L \le -0.415$ |
| IV: Deep Pin Sink | $5$ | $= 1$ | $\ge 3$ | $\Delta L \le -1.415$ |

### 2.1 Trailing-1 Fuel Depletion (`alpha_deplete`)

**Theorem 2.1** (`alpha_deplete`). Let $\alpha(n) = v_2(n + 1)$. If $n \ge 1$ and $n \equiv 7 \pmod 8$, then $T(n) = (3n + 1)/2$ and:
$$\alpha(T(n)) = \alpha(n) - 1.$$

*Proof.* Since $n \equiv 7 \pmod 8$, $3n + 1 \equiv 22 \equiv 6 \pmod 8$, so $s = v_2(3n+1) = 1$ and $T(n) = (3n+1)/2$. Adding 1 yields:
$$T(n)+1 = \frac{3n+1}{2}+1 = \frac{3(n+1)}{2}.$$
Because $\gcd(3, 2) = 1$, multiplying by 3 leaves the 2-adic valuation invariant ($v_2(3m) = v_2(m)$), while dividing an even integer $3(n+1)$ by 2 reduces $v_2$ by 1. Hence $v_2(T(n) + 1) = v_2(n + 1) - 1$. $\blacksquare$

### 2.2 Forced Spine Exit & Pin Routing (`bounded_7mod8_run` & `exit_3mod8_to_pin`)

**Theorem 2.2** (`bounded_7mod8_run`). For any odd $n \ge 1$ with $\alpha(n) = k + 2$ ($k \ge 0$), iterating $T$ exactly $k$ times lands strictly on Section II ($3 \pmod 8$):
$$T^k(n) \equiv 3 \pmod 8.$$

*Proof.* By induction on $k$. For $k = 0$, $\alpha(n) = 2 \iff v_2(n+1) = 2 \iff n \equiv 3 \pmod 8$ (for odd $n$). For $k + 1$, $\alpha(n) = k + 3 \ge 3 \iff n \equiv 7 \pmod 8$, so Theorem 2.1 gives $\alpha(T(n)) = k + 2$, and the induction hypothesis closes the claim. $\blacksquare$

**Theorem 2.3** (`exit_3mod8_to_pin`). If $n \ge 1$ and $n \equiv 3 \pmod 8$, then $T(n) = (3n + 1)/2$ routes strictly into Section III or Section IV:
$$T(n) \equiv 1 \pmod 8 \quad \text{or} \quad T(n) \equiv 5 \pmod 8.$$

*Proof.* Writing $n = 8m + 3$ gives $3n + 1 = 24m + 10 = 2(12m + 5)$, so $s = 1$ and $T(n) = 12m + 5 = 8m + (4m + 5)$. If $m$ is even, $T(n) \equiv 5 \pmod 8$; if $m$ is odd, $T(n) \equiv 1 \pmod 8$. $\blacksquare$

---

## 3. Exact $(3/2)^k$ Spine Identity & Carry-Buffer Lyapunov Glide

### 3.1 Exact Spine Scaling

While Theorem 1.1 bounds single-step bit-width growth by $\Delta L \le +1$ whenever $s = 1$, consecutive steps along a $7 \pmod 8$ spine grow by a factor of $3/2 \approx 2^{0.58496}$ per step rather than $2^1$, skipping carry overflows on $\approx 41.5\%$ of steps.

**Theorem 3.1** (`spine_exact_identity`). For every odd $n \ge 1$ with $\alpha(n) = k + 2$, the $k$-th iterate $T^k(n)$ satisfies the exact algebraic identity:
$$2^k(T^k(n)+1) = 3^k(n+1).$$

*Proof.* At each $7 \pmod 8$ step, $2(T(z) + 1) = 3(z + 1)$. Inducting $k$ times across the spine yields $2^k(T^k(n) + 1) = 3^k(n + 1)$. $\blacksquare$

### 3.2 Integer-Scaled Carry-Buffer Lyapunov Potential ($\Phi_5$)

Because $3^5 = 243 < 256 = 2^8$, we have $5 \log_2 3 < 8 \implies 5 \log_2(3/2) < 3$. Scaling active bit-width by 5 and trailing-1 fuel reserve by 3 defines an exact integer Lyapunov potential:
$$\Phi_5(n) = 5\,L(n) + 3\,(\alpha(n)-1).$$

| Transition Phase | Residue | $\Delta L(n)$ | $\Delta \alpha(n)$ | Net $\Delta \Phi_5$ |
|:---|:---:|:---:|:---:|:---:|
| I: Climb ($k$ steps) | $7$ | $\approx +0.585k$ | $-k$ | $\le +5$ |
| II: Exit (1 step) | $3$ | $\approx +0.585$ | $-1$ | $\le 0$ |
| III: Drain (1 step) | $1$ ($s \ge 2$) | $\le -0.415$ | $+\Delta\alpha_{\text{new}}$ | $\le -2.075 + 3\Delta\alpha_{\text{new}}$ |
| IV: Pin (1 step) | $5$ ($s \ge 3$) | $\le -1.415$ | $+\Delta\alpha_{\text{new}}$ | $\le -7.075 + 3\Delta\alpha_{\text{new}}$ |

**Theorem 3.2** (`spine_glide_bound`). For every odd $n \ge 1$ with $\alpha(n) = k + 2$, the potential $\Phi_5$ across the entire $k$-step $7 \pmod 8$ climb is bounded by:
$$\Phi_5(T^k(n)) \le \Phi_5(n) + 5.$$

*Proof.* Since $3^5 = 243 < 2^8$, induction in blocks of 5 gives $3^k \le 2^{\lfloor (8k+4)/5 \rfloor}$ (`three_pow_le_two_pow_eight_fifths`). Combining Theorem 3.1 with $n + 1 \le 2^{L(n)}$ yields:
$$2^{k+\lfloor \log_2 T^k(n)\rfloor} \le 2^k T^k(n) < 2^k(T^k(n)+1) = 3^k(n+1) \le 2^{\lfloor (8k+4)/5 \rfloor + L(n)}.$$
Thus $k + \lfloor \log_2 T^k(n) \rfloor < \lfloor (8k+4)/5 \rfloor + L(n)$, so $k + \lfloor \log_2 T^k(n) \rfloor \le \lfloor (8k+4)/5 \rfloor + \lfloor \log_2 n \rfloor$. Multiplying by 5 and using $5\lfloor (8k+4)/5 \rfloor \le 8k + 4$ (`Nat.mul_div_le`) gives $5\lfloor \log_2 T^k(n) \rfloor \le 5\lfloor \log_2 n \rfloor + 3k + 4$. By Theorem 2.2, $\alpha(T^k(n)) = 2$ while $\alpha(n) = k + 2$, so $3(\alpha(T^k(n)) - 1) - 3(\alpha(n) - 1) = -3k$. Adding the two inequalities cancels $3k$ identically and leaves $\Phi_5(T^k(n)) \le \Phi_5(n) + 4 \le \Phi_5(n) + 5$. $\blacksquare$

---

## 4. Non-Circular Boundary: Necessity vs. Sufficiency in the 3-Block Window

Theorem 3.2 proves that $\Phi_5$ cannot grow unboundedly during any spine climb, regardless of how large $k = \alpha(n) - 2$ is. Consequently, $\Phi_5$ can increase only at a Section III ($1 \pmod 8$) or Section IV ($5 \pmod 8$) pin reset, when stripping $s$ trailing zeros exposes a fresh block of $\alpha(n') \ge 4$ aligned trailing 1-bits from the upper reservoir $W$ ($\Delta \alpha_{\mathrm{new}} \ge 3$).

- **Necessary Condition (Unrefueled Window Bound):** Because one Section IV ($5 \pmod 8$) pin drains $\ge 7.075$ units of $\Phi_5$ while a single minimal expansion step gains $\approx 2.925$ units, at most $\lfloor 7.075 / 2.925 \rfloor = \lfloor 1.415 / 0.585 \rfloor = 2$ unrefueled expansion blocks can occur before a forced dissipative reset on Block 3.

- **Sufficient Condition (`ThreeBlockLyapunovDescent` — Isolated External Target):** Establishing sufficiency inside the 3-block search space requires proving that pin resets cannot refuel $\alpha_{\mathrm{new}} \ge 4$ across consecutive macro-blocks faster than $5s$ drains $L(n)$:

**Target 4.1** (`ThreeBlockLyapunovDescent`).
For every odd $n > 1$, there exists a pass count $1 \le M \le 3(L(n) + 2)$ within a 3-block macro-window such that:
$$\Phi_5(T^{M}(n)) < \Phi_5(n).$$

Because $\Phi_5(n) \in \mathbb{N}$ is strictly well-founded (`Nat`), proving Target 4.1 externally and submitting its flattened proof chain to the Lean 4 kernel immediately yields `collatz_closed` ($\forall n \ge 1, \exists M, T^M(n) = 1$) without any auxiliary axioms.

---

## 5. Complete Zero-Dependency Lean 4 Implementation (`ZeroRegimentLyapunov.lean`)

See `collatz/ZeroRegimentLyapunov.lean` (Lean 4 v4.14.0, zero external dependencies, zero `sorryAx`).

---

## Appendix A. Notation & Quick Reference

| Symbol | Meaning | Lean 4 |
|:---|:---|:---|
| $L(n)$ | Active bit-width | `activeWidth` |
| $c_{\mathrm{act}}(n)$ | Active carry register | `activeCarryDebt` |
| $\alpha(n)$ | Trailing 1-bit fuel | `val2 (n + 1)` |
| $T^k(n)$ | $k$-th Syracuse iterate | `Nat.repeat syrNext k n` |
| $\Phi_5(n)$ | Lyapunov potential | `lyapunovPhi` |
| Thm 1.1 | $L(T(n)) + s \le L(n) + 2$ | `activeWidth_step_bound` |
| Thm 2.1 | $7 \pmod 8 \implies \alpha$ drops 1 | `alpha_deplete` |
| Thm 2.2 | $\alpha = k+2 \implies T^k \equiv 3$ | `bounded_7mod8_run` |
| Thm 2.3 | $3 \pmod 8 \implies 1$ or $5$ | `exit_3mod8_to_pin` |
| Thm 3.1 | $2^k(T^k+1) = 3^k(n+1)$ | `spine_exact_identity` |
| Thm 3.2 | $\Phi_5$ glide $\le +5$ | `spine_glide_bound` |
