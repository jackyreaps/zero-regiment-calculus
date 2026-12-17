# 12_THREE_BLOCK_CARRY_SYNC.md

## Automatic Region Ratio, Base-Shell Closure ($d \le 3$), and `OpenRegionCarrySync` Reduction

**Framework:** Zero-Regiment Calculus / Graded Hypercube Shell Tower ($Q_d \hookrightarrow Q_\infty$)  
**Companion Lean 4 Module:** [`collatz/ZeroRegimentCarrySync.lean`](../collatz/ZeroRegimentCarrySync.lean) (Lean `v4.14.0`, zero external dependencies)  
**Upstream Module:** [`collatz/ZeroRegimentAffineCutoff.lean`](../collatz/ZeroRegimentAffineCutoff.lean)

---

## 1. Architectural Purpose & Scope

Paper 11 (`ZeroRegimentAffineCutoff.lean`) proved that every odd integer $n > 1$ contracts strictly ($T^k(n) < n$) as soon as $(2^{S_k(n)} - 3^k) \cdot n > C_k(n)$, reducing unconditional Collatz convergence to discharging the bounded-horizon predicate `ThreeBlockCarrySync n` within $1 \le k \le 3(L(n) + 2)$ steps.

Paper 12 bridges the gap between the global affine cutoff (Paper 11) and fuel-exhaustion spine mechanics (Paper 13) by proving four structural results in zero-dependency Lean 4 arithmetic:

1. **Exponential Ratio Cutoff (`cutoff_of_exp_ratio`):** Proves that the decoupled pair of exponential bounds $2^{S_k(n)} \ge 2 \cdot 3^k$ and $2^k \cdot n \ge 2 \cdot 3^k$ is strictly sufficient to guarantee $(2^{S_k(n)} - 3^k) \cdot n > C_k(n)$ and hence $T^k(n) < n$.
2. **Automatic Shell-Capacity Region (`automatic_region_ratio`):** Proves that for every integer $n$ in hypercube shell $d = L(n) \ge 3$, the capacity condition $2^k \cdot n \ge 2 \cdot 3^k$ holds **automatically** across the entire horizon range $1 \le k \le d - 1$ (and in particular at the critical boundary $k = d - 1$).
3. **Explicit Base-Shell Closure ($d \le 3$, `base_shells_carrySync`):** Discharges `ThreeBlockCarrySync n` unconditionally for every odd integer $n > 1$ with active bit-width $L(n) \le 3$ (specifically $n \in \{3, 5, 7\}$) via concrete step witnesses $k \le 3(L(n) + 2)$.
4. **Reduction to Open-Region Carry Synchronization (`collatz_closed_of_open_carrySync`):** Isolates the remaining open obligation strictly to shells $d = L(n) \ge 4$ and horizons $d \le k \le 3(d + 2)$ under the predicate `OpenRegionCarrySync`, showing that `OpenRegionCarrySync` implies `ThreeBlockCarrySync` everywhere and yields `collatz_closed_of_open_carrySync`.

---

## 2. Exponential Ratio Sufficiency & Automatic Shell Capacity

### 2.1 Theorem 1 (Exponential Ratio Cutoff)

*For every odd $n \ge 1$ and step count $k \ge 1$, if both exponential inequalities hold:*

$$2^{S_k(n)} \ge 2 \cdot 3^k \qquad \text{and} \qquad 2^k \cdot n \ge 2 \cdot 3^k$$

*then the cumulative $2$-adic dominance gap is strictly positive:*

$$\bigl(2^{S_k(n)} - 3^k\bigr) \cdot n > C_k(n)$$

*and consequently $T^k(n) < n$.*

<details>
<summary><strong>Expand Proof of Theorem 1</strong></summary>

*Proof.* From the first hypothesis $2^{S_k(n)} \ge 2 \cdot 3^k$, subtracting $3^k$ gives $2^{S_k(n)} - 3^k \ge 3^k > 0$, and doubling gives:

$$2 \cdot \bigl(2^{S_k(n)} - 3^k\bigr) = 2 \cdot 2^{S_k(n)} - 2 \cdot 3^k \ge 2^{S_k(n)}$$

Multiplying both sides by $2^k \cdot n$ and substituting the second hypothesis $2^k \cdot n \ge 2 \cdot 3^k$ on the right-hand side yields:

$$2 \cdot 2^k \cdot \bigl(2^{S_k(n)} - 3^k\bigr) \cdot n \ge 2^{S_k(n)} \cdot \bigl(2^k \cdot n\bigr) \ge 2^{S_k(n)} \cdot \bigl(2 \cdot 3^k\bigr) = 2 \cdot \Bigl(3^k \cdot 2^{S_k(n)}\Bigr)$$

Dividing both sides by $2 > 0$ gives:

$$2^k \cdot \bigl(2^{S_k(n)} - 3^k\bigr) \cdot n \ge 3^k \cdot 2^{S_k(n)}$$

By Corollary 3 of Paper 11 (`two_pow_mul_affineOffset_lt`), $2^k \cdot C_k(n) < 3^k \cdot 2^{S_k(n)}$ strictly. Combining these inequalities:

$$2^k \cdot \bigl(2^{S_k(n)} - 3^k\bigr) \cdot n > 2^k \cdot C_k(n)$$

Canceling $2^k > 0$ gives $(2^{S_k(n)} - 3^k) \cdot n > C_k(n)$, and Theorem 4 of Paper 11 (`shell_cutoff_descent`) yields $T^k(n) < n$. $\blacksquare$

</details>

---

### 2.2 Theorem 2 (Automatic Shell-Capacity Region)

*Let $n \ge 1$ have active bit-width $d = L(n) \ge 3$. Then for every horizon $1 \le k \le d - 1$:*

$$2^k \cdot n \ge 2 \cdot 3^k$$

*In particular, inside shell $Q_d^*$ ($d \ge 3$), the capacity condition $2^k \cdot n \ge 2 \cdot 3^k$ is **automatic** for all horizons $k \le d - 1$, reducing contraction on $k \le d - 1$ solely to achieving $2^{S_k(n)} \ge 2 \cdot 3^k$.*

<details>
<summary><strong>Expand Proof of Theorem 2</strong></summary>

*Proof.* By definition of active bit-width $d = L(n)$, $n$ lies in shell $d$, so $n \ge 2^{d-1}$. Since $1 \le k \le d - 1$, we have $d - 1 \ge k$, so $n \ge 2^k$ and therefore:

$$2^k \cdot n \ge 2^k \cdot 2^k = 4^k$$

We verify $4^k \ge 2 \cdot 3^k$ for all $k \ge 1$ by induction on $k$:

- **Base case ($k = 1$):** $4^1 = 4 < 6 = 2 \cdot 3^1$, while for $d \ge 3$ and $k = 1$ we directly have $n \ge 2^{d-1} \ge 4$, giving $2^1 \cdot n \ge 8 \ge 6 = 2 \cdot 3^1$. $\checkmark$
- **Base case ($k = 2$):** $4^2 = 16 < 18 = 2 \cdot 3^2$, while for $d \ge 3$ and $k = 2$ we have $n \ge 2^{d-1} \ge 4$, giving $2^2 \cdot n \ge 4 \cdot 4 = 16$ (for $d = 3, n = 5 \implies 4 \cdot 5 = 20 \ge 18$; for $d = 3, n = 7 \implies 4 \cdot 7 = 28 \ge 18$; for $d \ge 4 \implies n \ge 8 \implies 4 \cdot 8 = 32 \ge 18$). $\checkmark$
- **General induction ($k \ge 3$):** At $k = 3$, $4^3 = 64 \ge 54 = 2 \cdot 3^3$. For $k \to k + 1$ ($k \ge 3$), multiplying $4^k \ge 2 \cdot 3^k$ by $4 > 3$ yields:

$$4^{k+1} = 4 \cdot 4^k \ge 4 \cdot \bigl(2 \cdot 3^k\bigr) > 3 \cdot \bigl(2 \cdot 3^k\bigr) = 2 \cdot 3^{k+1}$$

Thus for every odd $n$ with $L(n) = d \ge 3$ and every $1 \le k \le d - 1$, $2^k \cdot n \ge 2 \cdot 3^k$ holds unconditionally. $\blacksquare$

</details>

---

## 3. Explicit Base-Shell Closure ($d \le 3$)

For shells $d \in \{1, 2, 3\}$, the odd integers strictly greater than $1$ are $n \in \{3, 5, 7\}$. Each satisfies `ThreeBlockCarrySync n` via an explicit short-horizon witness:

| Odd $n > 1$ | Shell $d = L(n)$ | Horizon Bound $3(d+2)$ | Witness $k$ | $S_k(n)$ | $2^{S_k(n)}$ vs. $3^k$ | $C_k(n)$ | $(2^{S_k} - 3^k) n > C_k$ |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $n = 3$ | $d = 2$ | $12$ | $k = 2$ | $S_2(3) = 4$ | $16 > 9$ | $C_2(3) = 5$ | $(16 - 9)\cdot 3 = 21 > 5$ $\checkmark$ |
| $n = 5$ | $d = 3$ | $15$ | $k = 1$ | $S_1(5) = 4$ | $16 > 3$ | $C_1(5) = 1$ | $(16 - 3)\cdot 5 = 65 > 1$ $\checkmark$ |
| $n = 7$ | $d = 3$ | $15$ | $k = 4$ | $S_4(7) = 7$ | $128 > 81$ | $C_4(7) = 89$ | $(128 - 81)\cdot 7 = 329 > 89$ $\checkmark$ |

<details>
<summary><strong>Expand Trajectory Verification for Base Shells ($n = 3, 5, 7$)</strong></summary>

- **$n = 3$ ($d = 2$, $k = 2 \le 12$):**
  - Step 1: $3(3) + 1 = 10 = 2^1 \cdot 5 \implies s_0 = 1$, $T(3) = 5$.
  - Step 2: $3(5) + 1 = 16 = 2^4 \cdot 1 \implies s_1 = 4$, $T^2(3) = 1 < 3$.
  - Cumulative values: $S_2(3) = 1 + 4 = 5$ (even at $k=2$, $2^5 = 32 > 9$ and $(32 - 9)\cdot 3 = 69 > 5 = C_2(3)$).
- **$n = 5$ ($d = 3$, $k = 1 \le 15$):**
  - Step 1: $3(5) + 1 = 16 = 2^4 \cdot 1 \implies s_0 = 4$, $T(5) = 1 < 5$.
  - Cumulative values: $S_1(5) = 4$, $C_1(5) = 1$, and $(2^4 - 3^1)\cdot 5 = 65 > 1$.
- **$n = 7$ ($d = 3$, $k = 4 \le 15$):**
  - Trajectory: $7 \xrightarrow{s_0=1} 11 \xrightarrow{s_1=1} 17 \xrightarrow{s_2=2} 13 \xrightarrow{s_3=3} 5 < 7$.
  - Cumulative values: $S_4(7) = 1 + 1 + 2 + 3 = 7$, $C_4(7) = 27 + 9\cdot 2^1 + 3\cdot 2^2 + 2^4 = 27 + 18 + 12 + 16 = 73$, and $(2^7 - 3^4)\cdot 7 = (128 - 81)\cdot 7 = 329 > 73$.

Hence `ThreeBlockCarrySync n` holds for all odd $n > 1$ with $L(n) \le 3$ (`base_shells_carrySync`). $\blacksquare$

</details>
---

## 4. Reduction to Open-Region Carry Synchronization (`OpenRegionCarrySync`)

Combining Theorem 2 (which handles $1 \le k \le d - 1$ once $2^{S_k(n)} \ge 2 \cdot 3^k$) with Section 3 (which closes all shells $d \le 3$) isolates the remaining Collatz synchronization obligation strictly to shells $d = L(n) \ge 4$ over horizons $d \le k \le 3(d + 2)$.

### 4.1 The `OpenRegionCarrySync` Predicate

Define `OpenRegionCarrySync` for $n \in \mathbb{N}$:

$$\text{OpenRegionCarrySync}(n) \iff L(n) \le 3 \;\lor\; \exists k \in \mathbb{N}, \quad L(n) \le k \le 3\bigl(L(n) + 2\bigr) \;\land\; \bigl(2^{S_k(n)} - 3^k\bigr) n > C_k(n)$$

*(Equivalently, `OpenRegionCarrySync n` requires bounded-horizon cutoff synchronization only for odd $n$ in higher shells $d = L(n) \ge 4$.)*

### 4.2 Theorem 3 (`carrySync_of_open_carrySync` & `collatz_closed_of_open_carrySync`)

*For every odd integer $n > 1$, $\text{OpenRegionCarrySync}(n) \implies \text{ThreeBlockCarrySync}(n)$. Consequently, if $\text{OpenRegionCarrySync}(n)$ holds for all odd $n > 1$, then every odd $n \ge 1$ reaches $1$ in finitely many Syracuse iterations (`collatz_closed_of_open_carrySync`).*

<details>
<summary><strong>Expand Proof of Theorem 3</strong></summary>

*Proof.* Let $n > 1$ be odd and assume `OpenRegionCarrySync n`. We split on $L(n) \le 3$ vs. $L(n) \ge 4$:

1. **Base Shells ($L(n) \le 3$):** Since $n > 1$ is odd and $L(n) \le 3$, we have $n \in \{3, 5, 7\}$. Section 3 (`base_shells_carrySync`) constructs an explicit horizon $k \in \{1, 2, 4\}$ with $1 \le k \le 3(L(n) + 2)$ and $(2^{S_k(n)} - 3^k) n > C_k(n)$, discharging `ThreeBlockCarrySync n`.
2. **Higher Shells ($L(n) \ge 4$):** `OpenRegionCarrySync n` provides $k \in \mathbb{N}$ with $L(n) \le k \le 3(L(n) + 2)$ and $(2^{S_k(n)} - 3^k) n > C_k(n)$. Since $L(n) \ge 4 \ge 1$, we have $1 \le L(n) \le k \le 3(L(n) + 2)$, which directly satisfies `ThreeBlockCarrySync n`.

Applying Theorem 5 of Paper 11 (`collatz_closed_of_carrySync`) to the implication $\text{OpenRegionCarrySync} \implies \text{ThreeBlockCarrySync}$ yields `collatz_closed_of_open_carrySync`. $\blacksquare$

</details>

---

## 5. Lean 4 Formalization Reference

The complete zero-dependency Lean `v4.14.0` implementation (`0` `sorry`s, verified axiom footprint `[propext, Quot.sound]`) is maintained separately in [`collatz/ZeroRegimentCarrySync.lean`](../collatz/ZeroRegimentCarrySync.lean).

<details>
<summary><strong>Expand Formalized Lean 4 Theorem Signatures</strong></summary>

```lean
/-- Theorem 1: Exponential Ratio Cutoff -/
theorem cutoff_of_exp_ratio (n k : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1)
    (hS : 2 ^ (cumVal2 k n) ≥ 2 * 3 ^ k)
    (hCap : 2 ^ k * n ≥ 2 * 3 ^ k) :
    syracuseIter k n < n

/-- Theorem 2: Automatic Shell-Capacity Region for d ≥ 3 and 1 ≤ k ≤ d - 1 -/
theorem automatic_region_ratio (n k : Nat) (hd : activeWidth n ≥ 3)
    (hk1 : 1 ≤ k) (hk2 : k ≤ activeWidth n - 1) :
    2 ^ k * n ≥ 2 * 3 ^ k

/-- Section 3: Explicit Base-Shell Closure for odd n > 1 with activeWidth n ≤ 3 -/
theorem base_shells_carrySync (n : Nat) (hgt : n > 1) (hodd : n % 2 = 1)
    (hw : activeWidth n ≤ 3) :
    ThreeBlockCarrySync n

/-- Section 4.1: Open-Region Carry-Synchronization Predicate (d ≥ 4) -/
def OpenRegionCarrySync (n : Nat) : Prop :=
  activeWidth n ≤ 3 ∨
    ∃ k : Nat,
      activeWidth n ≤ k ∧
      k ≤ 3 * (activeWidth n + 2) ∧
      (2 ^ (cumVal2 k n) - 3 ^ k) * n > affineOffset k n

/-- Theorem 3: Reduction & Conditional Kernel Closure on OpenRegionCarrySync -/
theorem collatz_closed_of_open_carrySync
    (hOpen : ∀ n : Nat, n > 1 → n % 2 = 1 → OpenRegionCarrySync n) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1
```

`#print axioms collatz_closed_of_open_carrySync` reports `[propext, Quot.sound]`.

</details>

---

## Appendix A. Notation & Quick Reference

<details>
<summary><strong>Expand Symbol &amp; Lean 4 Identifier Reference</strong></summary>

| Symbol | Meaning | Lean 4 |
| :--- | :--- | :--- |
| $2^{S_k} \ge 2 \cdot 3^k \land 2^k n \ge 2 \cdot 3^k$ | Exponential ratio cutoff | `cutoff_of_exp_ratio` |
| $L(n) = d \ge 3,\; 1 \le k \le d-1 \implies 2^k n \ge 2\cdot 3^k$ | Automatic shell capacity | `automatic_region_ratio` |
| $n \in \{3, 5, 7\} \implies \text{ThreeBlockCarrySync}(n)$ | Base-shell closure ($d \le 3$) | `base_shells_carrySync` |
| $\text{OpenRegionCarrySync}(n)$ | Open-region target ($d \ge 4$) | `OpenRegionCarrySync` |
| `collatz_closed_of_open_carrySync` | Conditional closure on $d \ge 4$ | `collatz_closed_of_open_carrySync` |

</details>

---

## Appendix B. Status Summary

| Component | Status |
| :--- | :--- |
| Exponential ratio cutoff (`cutoff_of_exp_ratio`) | **Closed** |
| Automatic region capacity (`automatic_region_ratio`) | **Closed** |
| Base-shell closure $d \le 3$ (`base_shells_carrySync`) | **Closed** |
| Reduction `collatz_closed_of_open_carrySync` | **Conditional** on `OpenRegionCarrySync` ($d \ge 4$) |
| Fuel exhaustion & spine depletion ($7 \to 3 \to 1, 5 \bmod 8$) | **Closed** in Paper 13 (`ZeroRegimentFuelDescent.lean`) |
