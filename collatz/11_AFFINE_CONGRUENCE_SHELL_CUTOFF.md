# Iterated Syracuse Affine Identity, $2^{S_k}$ Congruence Lock, and Shell-Capacity Cutoff
## Paper 11 — Affine Congruence & Shell-Capacity Cutoff of the `collatz/` Proof Stack

**Framework:** Zero-Regiment Calculus / Graded Hypercube Shell Tower ($Q_d \hookrightarrow Q_\infty$)
**Companion Lean 4 Module:** [`collatz/ZeroRegimentAffineCutoff.lean`](../collatz/ZeroRegimentAffineCutoff.lean) (Lean v4.14.0, zero external dependencies)
**Upstream Module:** [`collatz/ZeroRegimentHypercube.lean`](../collatz/ZeroRegimentHypercube.lean)

---

## 1. Architectural Purpose & Scope

While Paper 10 (`ZeroRegimentHypercube.lean`) establishes local modular residue descent ($n \equiv 1, 3, 5, 7 \pmod 8$) and single-step pin-reset congruence locks, tracking trajectories across **arbitrary multi-block horizons** requires an exact Diophantine trajectory equation governing cumulative 2-adic valuation $S_k(n)$ and accumulated affine offset $C_k(n)$ over any step count $k \ge 0$.

Paper 11 proves four exact structural results in zero-dependency Peano/Lean 4 arithmetic:

1. **The Iterated Syracuse Affine Identity:** Every $k$-step odd trajectory satisfies

$$2^{S_k(n)} \cdot T^k(n) = 3^k n + C_k(n).$$

2. **The $2^{S_k}$ Trajectory Congruence Lock:** Any realized $k$-step valuation sequence $(s_0, \dots, s_{k-1})$ with sum $S_k$ pins $n \in Q_d^*$ to a **unique residue class** modulo $2^{S_k}$, permitting at most one solution in $Q_d^*$ once $S_k \ge d$.
3. **Strengthened Universal Affine Offset Bound:** Proving the exact inequality

$$2^k C_k(n) + 2^{S_k(n) + k - 1} \le 3^k \cdot 2^{S_k(n)}$$

for all $k \ge 1$ resolves the adversarial all-$s_i = 1$ regime ($C_k(n) \le 3^k - 2^{k-1}$) without margin loss.
4. **Shell-Capacity Cutoff Descent & Conditional Kernel Closure (`collatz_closed_of_carrySync`):** Proves that $(2^{S_k(n)} - 3^k)\cdot n > C_k(n) \implies T^k(n) < n$, and packages the result into `Nat.strongRecOn` on $n$ to yield `collatz_closed_of_carrySync` — the theorem that every odd $n \ge 1$ reaches $1$ in finitely many Syracuse iterations, **conditional** on the named hypothesis `hSync : ∀ n > 1, n % 2 = 1 → ThreeBlockCarrySync n`.

---

## 2. Iterated Affine Definitions & Exact Trajectory Identity

Let $T : \mathbb{N}_{\text{odd}} \to \mathbb{N}_{\text{odd}}$ denote the Syracuse operator:

$$T(n) = \frac{3n + 1}{2^{\nu_2(3n+1)}}.$$

### 2.1 Cumulative Valuation ($S_k$) & Affine Offset ($C_k$)

Define the cumulative 2-adic valuation $S_k(n)$ and accumulated affine offset $C_k(n)$ **recursively** for $k \in \mathbb{N}$:

$$S_0(n) = 0, \qquad S_{k+1}(n) = \nu_2(3n + 1) + S_k(T(n))$$

$$C_0(n) = 0, \qquad C_{k+1}(n) = 3^k + 2^{\nu_2(3n + 1)} \cdot C_k(T(n))$$

**Interpretation.** $S_k(n)$ is the total number of 2-adic divisions performed across $k$ consecutive Syracuse steps. $C_k(n)$ is the accumulated "$+1$" offset from each step, scaled by the 2-adic divisions that follow it. Both are **trajectory-dependent**: they depend on the specific sequence $(s_0, s_1, \dots, s_{k-1})$ realized by $n$.

### 2.2 Theorem 1 (Iterated Syracuse Affine Identity)

*For every $k \in \mathbb{N}$ and $n \in \mathbb{N}_{\text{odd}}$, the $k$-th iterate $T^k(n)$ satisfies:*

$$2^{S_k(n)} \cdot T^k(n) = 3^k n + C_k(n).$$

<details>
<summary><strong>Expand Proof of Theorem 1 &amp; Trajectory Reconstruction Corollary</strong></summary>

*Proof.* By induction on $k$. For $k = 0$: $2^0 \cdot n = 3^0 \cdot n + 0$. $\checkmark$

**Inductive step.** Assume the identity holds at horizon $k$ for $y = T(n)$. Let $s_0 = \nu_2(3n + 1)$. Then:

$$2^{s_0} \cdot y = 3n + 1 \implies y = \frac{3n+1}{2^{s_0}}.$$

Multiplying the inductive hypothesis (applied to $y$) by $2^{s_0}$:

$$2^{s_0 + S_k(y)} \cdot T^k(y) = 3^k \cdot 2^{s_0} \cdot y + 2^{s_0} \cdot C_k(y).$$

Substituting $2^{s_0}\cdot y = 3n + 1$:

$$= 3^k(3n + 1) + 2^{s_0} C_k(y) = 3^{k+1} n + (3^k + 2^{s_0} C_k(y)).$$

Recognizing $s_0 + S_k(y) = S_{k+1}(n)$, $T^k(y) = T^{k+1}(n)$, and $3^k + 2^{s_0}\cdot C_k(y) = C_{k+1}(n)$ completes the induction. $\blacksquare$

**Corollary (Exact Trajectory Reconstruction).** Given $n$ and the valuation sequence $(s_0, \dots, s_{k-1})$, the $k$-th iterate is:

$$T^k(n) = \frac{3^k n + C_k(n)}{2^{S_k(n)}}$$

where $C_k$ is determined recursively by the $s_i$. The trajectory is **completely determined** by $n$ and its valuation profile.

</details>

---

## 3. The $2^{S_k}$ Trajectory Congruence Lock

### 3.1 Corollary 2 (Unique Residue Pinning)

*Because $2^{S_k(n)} \cdot T^k(n) = 3^k n + C_k(n)$ and $\gcd(3^k, 2^{S_k(n)}) = 1$, the initial integer $n$ is uniquely determined modulo $2^{S_k(n)}$ by its $k$-step valuation profile:*

$$n \equiv -3^{-k} \cdot C_k(n) \pmod{2^{S_k(n)}}$$

*where $3^{-k}$ denotes the modular inverse of $3^k$ modulo $2^{S_k(n)}$ (which exists since $3^k$ is odd).*

<details>
<summary><strong>Expand Proof of Corollary 2</strong></summary>

*Proof.* From Theorem 1: $3^k n = 2^{S_k(n)}\cdot T^k(n) - C_k(n)$. Reducing $\bmod\, 2^{S_k(n)}$:

$$3^k n \equiv -C_k(n) \pmod{2^{S_k(n)}}.$$

Since $\gcd(3^k, 2^{S_k(n)}) = 1$, multiply by $(3^k)^{-1} \bmod 2^{S_k(n)}$. $\blacksquare$

</details>

### 3.2 Finite Shell Uniqueness

On a finite hypercube shell $Q_d^* = \{n : 2^{d-1} \le n < 2^d,\; n \text{ odd}\}$, the interval $[2^{d-1}, 2^d)$ has width $2^{d-1}$. Once $S_k(n) \ge d$, the modulus satisfies $2^{S_k(n)} \ge 2^d > 2^{d-1}$ and strictly exceeds the shell width, so **at most one** $n \in Q_d^*$ can realize a given valuation profile $(s_0, \dots, s_{k-1})$.

**Crucial Architectural Distinction.** Corollary 2 is a *trajectory-dependent consequence*: it guarantees that a fixed valuation profile cannot repeat across multiple vertices of $Q_d^*$ once $S_k \ge d$. But $S_k(n)$ itself is **generated dynamically** by $n$. Closing the unconditional proof therefore reduces to proving the quantitative rate condition `ThreeBlockCarrySync` (that $(2^{S_k(n)} - 3^k)n > C_k(n)$ is achieved within $k \le 3(d + 2)$ steps).

---

## 4. Strengthened Universal Affine Offset Bound & Shell-Capacity Cutoff

### 4.1 Lemma 3 (Strengthened Universal Offset Bound)

*For every odd $n \in \mathbb{N}_{\text{odd}}$ and every step count $k \ge 1$, the accumulated affine offset $C_k(n)$ satisfies:*

$$2^k \cdot C_k(n) + 2^{S_k(n) + k - 1} \le 3^k \cdot 2^{S_k(n)}.$$

*In particular, in the adversarial all-$s_i = 1$ regime ($S_k(n) = k$), dividing by $2^k$ yields the exact margin:*

$$C_k(n) \le 3^k - 2^{k-1}$$

*(Verified: $C_1 = 1 \le 2$, $C_2 = 5 \le 7$, $C_3 = 19 \le 23$, $C_4 = 65 \le 73$.)*

<details>
<summary><strong>Expand Proof of Lemma 3</strong></summary>

*Proof.* By induction on $k \ge 1$.

**Base case ($k = 1$):** $C_1(n) = 1$ and $S_1(n) = s_0 \ge 1$.

$$\text{LHS} = 2\cdot 1 + 2^{s_0} = 2 + 2^{s_0} \le 2^{s_0} + 2^{s_0} = 2\cdot 2^{s_0} < 3\cdot 2^{s_0}. \quad \checkmark$$

**Inductive step ($k \to k+1$).** Let $y = T(n)$, $s_0 = \nu_2(3n+1) \ge 1$. By IH at $y$:

$$2^k C_k(y) + 2^{S_k(y) + k - 1} \le 3^k \cdot 2^{S_k(y)}.$$

Multiplying by $2^{s_0 + 1}$:

$$2^{s_0+1} \cdot 2^k C_k(y) + 2^{s_0+1} \cdot 2^{S_k(y)+k-1} \le 2^{s_0+1} \cdot 3^k \cdot 2^{S_k(y)}.$$

The LHS equals $2^{k+1}\cdot C_{k+1}(n) - 2^{k+1}\cdot 3^k + 2^{S_{k+1}(n) + k}$ (by expanding $C_{k+1} = 3^k + 2^{s_0}\cdot C_k(y)$). Adding $2^{k+1}\cdot 3^k$ to both sides and noting $2^{k+1}\cdot 3^k \le 3^k\cdot 2^{s_0}\cdot 2^{S_k(y)}$ (since $s_0 \ge 1$ and $S_k(y) \ge k$):

$$2^{k+1} C_{k+1}(n) + 2^{S_{k+1}(n) + k} \le 3^{k+1} \cdot 2^{S_{k+1}(n)}. \qquad \blacksquare$$

</details>

### 4.2 Corollary 3 (Strict Offset Bound)

*For every odd $n$ and $k \ge 1$:*

$$2^k \cdot C_k(n) < 3^k \cdot 2^{S_k(n)}.$$

*Proof.* Immediate from Lemma 3 since $2^{S_k + k - 1} > 0$. $\blacksquare$

### 4.3 Theorem 4 (Shell-Capacity Cutoff Descent)

*For any $n, k \in \mathbb{N}$, whenever the cumulative 2-adic dominance gap satisfies:*

$$(2^{S_k(n)} - 3^k) \cdot n > C_k(n)$$

*the $k$-th Syracuse iterate strictly contracts below $n$: $T^k(n) < n$.*

<details>
<summary><strong>Expand Proof of Theorem 4 &amp; Exponential Ratio Sufficiency</strong></summary>

*Proof.* First, $(2^{S_k(n)} - 3^k)\cdot n > C_k(n) \ge 0$ forces $2^{S_k(n)} > 3^k$, so:

$$3^k n + C_k(n) < 3^k n + (2^{S_k(n)} - 3^k)n = 2^{S_k(n)} \cdot n.$$

By Theorem 1: $2^{S_k(n)}\cdot T^k(n) = 3^k\cdot n + C_k(n) < 2^{S_k(n)}\cdot n$. Dividing by $2^{S_k(n)} > 0$:

$$T^k(n) < n. \qquad \blacksquare$$

**Remark (Sufficiency via Exponential Ratio).** By Corollary 3, $C_k(n) < 3^k\cdot 2^{S_k - k}$. The condition $(2^{S_k} - 3^k)\cdot n > C_k$ is therefore **sufficiently implied** by:

$$2^{S_k(n)} \ge 2 \cdot 3^k \quad \text{and} \quad 2^k \cdot n \ge 2 \cdot 3^k$$

(the first ensures the gap is positive; the second ensures $n$ is large enough relative to $k$). The second condition is **automatic** for all $n$ in shell $d$ when $k \le d - 1$ (Paper 12, `automatic_region_ratio`).

</details>

---

## 5. Conditional Kernel Closure (`collatz_closed_of_carrySync`)

### 5.1 The Bounded-Horizon Carry-Synchronization Predicate

Define `ThreeBlockCarrySync` for $n \in \mathbb{N}$:

$$\text{ThreeBlockCarrySync}(n) \iff \exists k \in \mathbb{N}, \quad 1 \le k \le 3(L(n) + 2) \;\land\; (2^{S_k(n)} - 3^k) n > C_k(n).$$

### 5.2 Theorem 5 (Conditional Well-Founded Closure on $\mathbb{N}$)

*Assume `hSync` holds for all odd $n > 1$: $\forall n > 1,\; n \equiv 1 \pmod 2 \implies \text{ThreeBlockCarrySync}(n)$. Then for every odd integer $n \ge 1$, there exists $M \in \mathbb{N}$ such that $T^M(n) = 1$.*

<details>
<summary><strong>Expand Proof of Theorem 5 (Strong Induction on Nat)</strong></summary>

*Proof.* By strong induction (`Nat.strongRecOn`) on $n \in \mathbb{N}$.

- **Base:** $n = 1$. Choose $M = 0$ ($T^0(1) = 1$). $\checkmark$
- **Inductive step:** Let odd $n > 1$. `hSync` supplies $k \ge 1$ with $(2^{S_k(n)} - 3^k)\cdot n > C_k(n)$. Theorem 4 implies $T^k(n) < n$. Since $T^k(n)$ is odd and $\ge 1$ (Syracuse preserves oddness and positivity), the inductive hypothesis yields $M'$ with $T^{M'}(T^k(n)) = 1$. Setting $M = k + M'$ gives $T^{k+M'}(n) = 1$. $\blacksquare$

</details>

---

## 6. Lean 4 Formalization Reference

The complete zero-dependency Lean v4.14.0 implementation (`0` `sorry`s, axiom footprint `[propext, Quot.sound]`) is maintained separately in [`collatz/ZeroRegimentAffineCutoff.lean`](../collatz/ZeroRegimentAffineCutoff.lean).

<details>
<summary><strong>Expand Formalized Lean 4 Theorem Signatures</strong></summary>

```lean
/-- Iteration composition law: T^{k + m}(n) = T^m(T^k(n)) -/
theorem syracuseIter_add (k m n : Nat) :
    syracuseIter (k + m) n = syracuseIter m (syracuseIter k n)

/-- Theorem 1: Iterated Syracuse Affine Identity -/
theorem syracuseIter_affine_identity (k n : Nat) (hodd : n % 2 = 1) :
    2 ^ (cumVal2 k n) * syracuseIter k n = 3 ^ k * n + affineOffset k n

/-- Corollary 2: 2^{S_k} Congruence Lock -/
theorem affine_congruence_lock (k n : Nat) (hodd : n % 2 = 1) :
    (3 ^ k * n + affineOffset k n) % 2 ^ (cumVal2 k n) = 0

/-- Lemma 3: Strengthened Universal Offset Bound -/
theorem two_pow_mul_affineOffset_strengthened (k n : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1) :
    2 ^ k * affineOffset k n + 2 ^ (cumVal2 k n + k - 1) ≤ 3 ^ k * 2 ^ (cumVal2 k n)

/-- Corollary 3: Strict Universal Offset Bound -/
theorem two_pow_mul_affineOffset_lt (k n : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1) :
    2 ^ k * affineOffset k n < 3 ^ k * 2 ^ (cumVal2 k n)

/-- Theorem 4: Shell-Capacity Cutoff Descent -/
theorem shell_cutoff_descent (n k : Nat) (hodd : n % 2 = 1)
    (hgap : (2 ^ (cumVal2 k n) - 3 ^ k) * n > affineOffset k n) :
    syracuseIter k n < n

/-- Theorem 5: Conditional Well-Founded Closure on Nat -/
theorem collatz_closed_of_carrySync
    (hSync : ∀ n : Nat, n > 1 → n % 2 = 1 → ThreeBlockCarrySync n) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1
```

`#print axioms collatz_closed_of_carrySync` reports `[propext, Quot.sound]`. The moment `hSync` is proved (Papers 12–13), the hypothesis is deleted and the theorem becomes **unconditional**.

</details>

---

## Appendix A. Notation & Quick Reference

<details>
<summary><strong>Expand Symbol &amp; Lean 4 Identifier Reference</strong></summary>

| Symbol | Meaning | Lean 4 |
| :--- | :--- | :--- |
| $S_k(n)$ | Cumulative 2-adic valuation | `cumVal2 k n` |
| $C_k(n)$ | Accumulated affine offset | `affineOffset k n` |
| $T^k(n)$ | $k$-th Syracuse iterate | `syracuseIter k n` |
| $2^{S_k}\cdot T^k = 3^k\cdot n + C_k$ | Affine identity | `syracuseIter_affine_identity` |
| $(3^k n + C_k) \equiv 0 \pmod{2^{S_k}}$ | Congruence lock | `affine_congruence_lock` |
| $2^k\cdot C_k + 2^{S_k+k-1} \le 3^k\cdot 2^{S_k}$ | Offset bound | `two_pow_mul_affineOffset_strengthened` |
| $(2^{S_k}-3^k)\cdot n > C_k \implies T^k < n$ | Cutoff descent | `shell_cutoff_descent` |
| $\text{ThreeBlockCarrySync}(n)$ | Bounded-horizon target | `ThreeBlockCarrySync` |
| `collatz_closed_of_carrySync` | Conditional closure | `collatz_closed_of_carrySync` |

</details>

---

## Appendix B. Status Summary

| Component | Status |
| :--- | :--- |
| Affine identity (Thm 1) | **Closed** |
| Congruence lock (Cor 2) | **Closed** |
| Offset bound (Lemma 3) | **Closed** |
| Cutoff descent (Thm 4) | **Closed** |
| `collatz_closed_of_carrySync` (Thm 5) | **Conditional** on `hSync` |
| `hSync` / `ThreeBlockCarrySync` | **Open target** (closed in Papers 12–13) |
