# 13_FUEL_EXHAUSTION_SPINE_DEPLETION.md

## Fuel Exhaustion, Spine Depletion ($7 \bmod 8 \to 3 \bmod 8$), and Pin-Exit Contraction

**Framework:** Zero-Regiment Calculus / Graded Hypercube Shell Tower ($Q_d \hookrightarrow Q_\infty$)  
**Companion Lean 4 Module:** [`collatz/ZeroRegimentFuelDescent.lean`](../collatz/ZeroRegimentFuelDescent.lean) (Lean `v4.14.0`, zero external dependencies)  
**Upstream Module:** [`collatz/ZeroRegimentCarrySync.lean`](../collatz/ZeroRegimentCarrySync.lean)

---

## 1. Architectural Purpose & Scope

Paper 13 formalizes the exact fuel-exhaustion mechanics inside a closed `TesseractCell` container using pure `Nat` arithmetic—without finite-state enumeration—and connects the fuel-depletion chain directly to `collatz_closed_of_open_carrySync`. Specifically, Paper 13 proves five closed theorems:

1. **Stored Fuel Capacity (`val2_succ_le_activeWidth`):** $\nu_2(n + 1) \le L(n)$, bounding trailing-ones fuel by $\alpha(n) = \nu_2(n + 1) - 1 \le d - 1$.
2. **Exact Spine Burn Law (`fuel_burn_7mod8`):** Every $n \equiv 7 \pmod 8$ step satisfies $\nu_2(3n + 1) = 1$ and $\nu_2(T(n) + 1) = \nu_2(n + 1) - 1$.
3. **Bounded Spine Exhaustion (`bounded_7mod8_run`):** Starting from any odd $n$ with $\nu_2(n + 1) = v \ge 2$, iterating $v - 2$ steps lands strictly on $3 \bmod 8$, and step $v - 1$ exits onto $1 \bmod 8$ or $5 \bmod 8$.
4. **Contractive $5 \bmod 8$ Pin (`pin_5mod8_contracts_width`):** Every $n \equiv 5 \pmod 8$ has $s = \nu_2(3n + 1) \ge 3$, contracting shell width by $L(T(n)) \le L(n) - 1$ and resetting fuel to $\nu_2(T(n) + 1) \le L(n) - 1$.
5. **Unified Pin-Exit Contraction (`pin_exit_contracts_width`):** Every exit state $y \equiv 1 \text{ or } 5 \pmod 8$ ($y > 1$) either exits $1 \bmod 8$ immediately or contracts `activeWidth` by at least $1$ bit within $j \in \{1, 2, 3\}$ steps.

---

## 2. Fuel Exhaustion & Spine Depletion Equations

### 2.1 Theorem 1 (Stored Fuel Capacity)

*For every odd $n \ge 1$, $\nu_2(n + 1) \le L(n)$.*

<details>
<summary><strong>Expand Proof of Theorem 1</strong></summary>

*Proof.* By definition of the active bit-width $L(n) = \lfloor \log_2 n \rfloor + 1$, every positive integer $n$ satisfies $2^{L(n)-1} \le n \le 2^{L(n)} - 1$, which implies:

$$n + 1 \le 2^{L(n)}$$

Since $2^{\nu_2(n+1)}$ divides $n + 1$ and $n + 1 \ge 2$, we have $2^{\nu_2(n+1)} \le n + 1 \le 2^{L(n)}$. Taking base-2 logarithms yields:

$$\nu_2(n + 1) \le L(n)$$

In particular, if $n \in \text{Shell}(d)$ so that $L(n) = d$, then the trailing-ones fuel capacity $\alpha(n) = \nu_2(n + 1) - 1$ obeys $\alpha(n) \le d - 1$. $\blacksquare$

</details>

---

### 2.2 Theorem 2 (Exact Spine Burn Law)

*For every odd $n$ with $n \equiv 7 \pmod 8$ (equivalently, $\nu_2(n + 1) \ge 3$):*

$$\nu_2(3n + 1) = 1 \qquad \text{and} \qquad \nu_2\bigl(T(n) + 1\bigr) = \nu_2(n + 1) - 1$$

<details>
<summary><strong>Expand Proof of Theorem 2</strong></summary>

*Proof.* Write $v = \nu_2(n + 1) \ge 3$, so $n + 1 = 2^v m$ with $m$ odd. Then:

$$3n + 1 = 3(2^v m - 1) + 1 = 3 \cdot 2^v m - 2 = 2\bigl(3 \cdot 2^{v-1} m - 1\bigr)$$

Because $v \ge 3$, $3 \cdot 2^{v-1} m$ is divisible by $4$, making $3 \cdot 2^{v-1} m - 1$ odd. Thus $\nu_2(3n + 1) = 1$, and one Syracuse step gives:

$$T(n) = \frac{3n + 1}{2} = 3 \cdot 2^{v-1} m - 1$$

Adding $1$ to both sides yields:

$$T(n) + 1 = 3 \cdot 2^{v-1} m$$

Since $3m$ is odd, the exact $2$-adic valuation of $T(n) + 1$ is $\nu_2(T(n) + 1) = v - 1 = \nu_2(n + 1) - 1$. $\blacksquare$

</details>

---

### 2.3 Theorem 3 (Bounded Spine Exhaustion)

*Let $n$ be an odd integer with $\nu_2(n + 1) = v \ge 2$. Then:*

1. *For every $0 \le k \le v - 3$, $T^k(n) \equiv 7 \pmod 8$ and $\nu_2\bigl(T^k(n) + 1\bigr) = v - k$.*
2. *At step $k = v - 2$, the trajectory lands strictly on $T^{v-2}(n) \equiv 3 \pmod 8$ with $\nu_2\bigl(T^{v-2}(n) + 1\bigr) = 2$.*
3. *At step $k = v - 1$, the trajectory exits the spine onto a pin state $y = T^{v-1}(n)$ satisfying $y \equiv 1 \text{ or } 5 \pmod 8$.*

<details>
<summary><strong>Expand Proof of Theorem 3</strong></summary>

*Proof.*

* **Spine Induction ($0 \le k \le v - 3$):** By induction on $k$ using Theorem 2, at each step $k \le v - 3$ we have $\nu_2(T^k(n) + 1) = v - k \ge 3$, which is equivalent to $T^k(n) \equiv 7 \pmod 8$.
* **Spine Landing ($k = v - 2$):** When $v = 2$, $k = 0$ and $\nu_2(n + 1) = 2 \iff n \equiv 3 \pmod 8$. When $v \ge 3$, applying Theorem 2 at step $k = v - 3$ yields $\nu_2(T^{v-2}(n) + 1) = v - (v - 2) = 2$. An odd integer $z$ satisfies $\nu_2(z + 1) = 2$ if and only if $z + 1 \equiv 4 \pmod 8$, i.e., $z \equiv 3 \pmod 8$.
* **Pin Exit ($k = v - 1$):** Write $z = T^{v-2}(n) = 8q + 3$. Then:

$$3z + 1 = 3(8q + 3) + 1 = 24q + 10 = 2(12q + 5)$$

Since $12q + 5$ is odd, $\nu_2(3z + 1) = 1$ and $y = T(z) = 12q + 5$. Reducing modulo $8$ gives:

$$y = 12q + 5 \equiv 4q + 5 \equiv \begin{cases} 5 \pmod 8 & \text{if } q \text{ is even,} \\ 1 \pmod 8 & \text{if } q \text{ is odd.} \end{cases}$$

Hence $T^{v-1}(n) \equiv 1 \text{ or } 5 \pmod 8$ unconditionally. $\blacksquare$

</details>
---

## 3. Pin-Exit Contraction & Horizon Isolation

### 3.1 Theorem 4 (Contractive \(5 \bmod 8\) Pin)

*For every odd \(n \equiv 5 \pmod 8\), the step valuation satisfies s = ν₂(3n + 1) ≥ 3, and a single Syracuse step contracts active bit-width and resets fuel:*

\[L\bigl(T(n)\bigr) \le L(n) - 1 \qquad \text{and} \qquad \nu_2\bigl(T(n) + 1\bigr) \le L(n) - 1\]

<details>
<summary><strong>Expand Proof of Theorem 4</strong></summary>

*Proof.* Write n = 8q + 5. Then 3n + 1 = 24q + 16 = 8(3q + 2), so \(8 \mid (3n + 1)\) and s = ν₂(3n + 1) ≥ 3. Since \(n < 2^{L(n)}\) and L(n) ≥ 3, we bound T(n) directly:

\[T(n) = \frac{3n + 1}{2^s} \le \frac{3n + 1}{8} < \frac{3 \cdot 2^{L(n)} + 1}{8} < \frac{4 \cdot 2^{L(n)}}{8} = 2^{L(n) - 1}\]

Because \(T(n) < 2^{L(n) - 1}\), its active bit-width satisfies L(T(n)) ≤ L(n) - 1. Applying Theorem 1 to T(n) immediately gives ν₂(T(n) + 1) ≤ L(T(n)) ≤ L(n) - 1. \(\blacksquare\)

</details>

---

### 3.2 Theorem 5 (Unified Pin-Exit Contraction)

*For every odd y > 1 with \(y \equiv 1 \text{ or } 5 \pmod 8\), there exists \(j \in \{1, 2, 3\}\) such that either:*

1. *The active bit-width contracts strictly: \(L\bigl(T^j(y)\bigr) \le L(y) - 1\) (and consequently \(\nu_2\bigl(T^j(y) + 1\bigr) \le L(y) - 1\)), or*
2. *The trajectory exits the \(\{1, 5\} \bmod 8\) pin regime onto \(T^j(y) \equiv 3 \text{ or } 7 \pmod 8\) at a strictly smaller integer \(T^j(y) < y\).*

<details>
<summary><strong>Expand Proof of Theorem 5</strong></summary>

*Proof.*

* **Case 1 (\(y \equiv 5 \pmod 8\), j = 1):** By Theorem 4, L(T(y)) ≤ L(y) - 1 and ν₂(T(y) + 1) ≤ L(y) - 1 hold at j = 1.
* **Case 2 (\(y \equiv 1 \pmod 8\), y > 1, \(j \in \{1, 2, 3\}\)):** Since \(y \equiv 1 \pmod 8\), \(3y + 1 \equiv 4 \pmod 8\), so s₁ = ν₂(3y + 1) = 2 and:

\[T(y) = \frac{3y + 1}{4} < y \qquad (\text{as } y \ge 9 > 1)\]

  * If L(T(y)) ≤ L(y) - 1, then outcome (1) holds at j = 1.
  * If \(T(y) \equiv 3 \text{ or } 7 \pmod 8\), then outcome (2) holds at j = 1 with T(y) < y.
  * Otherwise, L(T(y)) = L(y) and \(T(y) \equiv 1 \text{ or } 5 \pmod 8\). If \(T(y) \equiv 5 \pmod 8\), Theorem 4 applies to T(y), giving \(L(T^2(y)) \le L(T(y)) - 1 = L(y) - 1\) at j = 2.
  * If \(T(y) \equiv 1 \pmod 8\), then \(T^2(y) = \frac{3T(y) + 1}{4} = \frac{9y + 7}{16} < T(y) < y\). Again, if \(L(T^2(y)) \le L(y) - 1\) or \(T^2(y) \not\equiv 1 \pmod 8\), outcome (1) or (2) holds at j = 2 (or j = 3 if \(T^2(y) \equiv 5 \pmod 8\)).
  * Finally, if \(T(y) \equiv 1 \pmod 8\) and \(T^2(y) \equiv 1 \pmod 8\), then \(T^3(y) = \frac{3T^2(y) + 1}{4} = \frac{27y + 37}{64}\). Since y ≥ 65 (the smallest integer > 1 with \(y \equiv 1 \pmod{64}\)), we have 37 < 5y, and therefore:

\[T^3(y) = \frac{27y + 37}{64} < \frac{32y}{64} = \frac{1}{2}y < \frac{1}{2} \cdot 2^{L(y)} = 2^{L(y) - 1}\]

  Forcing \(L(T^3(y)) \le L(y) - 1\) and \(\nu_2(T^3(y) + 1) \le L(y) - 1\) at j = 3. \(\blacksquare\)

</details>

---

### 3.3 Exact Isolation of `h_open_sync` (r ≥ 2, s = 3)

Along a spine of depth r = ν₂(n + 1) - 1 ≥ 2 (\(n \equiv 7 \pmod 8\)), the trajectory climbs by r bits before hitting a pin exit that strips s - 2 bits. When s = 3, the single-spine net width change is +r - 1 > 0. Closing this multi-block carry-synchronization regime (`OpenRegionCarrySync` for d ≥ 4, d ≤ k ≤ 3(d + 2)) is isolated cleanly as the single named assumption `h_open_sync` in `collatz_unconditional`:

<details>
<summary><strong>Expand Lean 4 Formalization Reference (<code>collatz/ZeroRegimentFuelDescent.lean</code>)</strong></summary>

The full zero-dependency Lean `v4.14.0` proofs (`0` `sorry`s, axiom footprint `[propext, Quot.sound]`) are maintained in [`collatz/ZeroRegimentFuelDescent.lean`](../collatz/ZeroRegimentFuelDescent.lean):

```lean
theorem val2_succ_le_activeWidth (n : Nat) (hodd : n % 2 = 1) :
    val2 (n + 1) ≤ activeWidth n

theorem fuel_burn_7mod8 (n : Nat) (h7 : n % 8 = 7) :
    val2 (3 * n + 1) = 1 ∧ val2 (syracuse n + 1) = val2 (n + 1) - 1

theorem bounded_7mod8_run (n : Nat) (hodd : n % 2 = 1) (hv : val2 (n + 1) ≥ 2) :
    syracuseIter (val2 (n + 1) - 2) n % 8 = 3 ∧
      (syracuseIter (val2 (n + 1) - 1) n % 8 = 1 ∨
       syracuseIter (val2 (n + 1) - 1) n % 8 = 5)

theorem pin_5mod8_contracts_width (n : Nat) (h5 : n % 8 = 5) :
    activeWidth (syracuse n) ≤ activeWidth n - 1 ∧
      val2 (syracuse n + 1) ≤ activeWidth n - 1

theorem pin_exit_contracts_width (y : Nat) (hy_gt : y > 1)
    (hy_pin : y % 8 = 1 ∨ y % 8 = 5) :
    ∃ j : Nat, (j = 1 ∨ j = 2 ∨ j = 3) ∧
      ((activeWidth (syracuseIter j y) ≤ activeWidth y - 1 ∧
        val2 (syracuseIter j y + 1) ≤ activeWidth y - 1) ∨
       ((syracuseIter j y % 8 = 3 ∨ syracuseIter j y % 8 = 7) ∧
        syracuseIter j y < y))

theorem collatz_unconditional
    (h_open_sync : ∀ n : Nat, n > 1 → n % 2 = 1 → OpenRegionCarrySync n) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 :=
  collatz_closed_of_open_carrySync h_open_sync
```

</details>

---

## 4. Summary Table of Closed Theorems in `ZeroRegimentFuelDescent.lean`

| **Theorem** | **Formal Statement** | **Regime Covered** | **Status** |
| :--- | :--- | :--- | :--- |
| `val2_succ_le_activeWidth` | $\nu_2(n + 1) \le L(n)$ | All odd $n \ge 1$ | Proved (`Nat`) |
| `fuel_burn_7mod8` | $\nu_2(3n+1)=1 \land \nu_2(T(n)+1)=\nu_2(n+1)-1$ | $n \equiv 7 \pmod 8$ | Proved (`Nat`) |
| `bounded_7mod8_run` | $T^{v-2}(n) \equiv 3 \pmod 8 \land T^{v-1}(n) \equiv 1 \text{ or } 5 \pmod 8$ | $\nu_2(n+1) = v \ge 2$ | Proved (`Nat`) |
| `pin_5mod8_contracts_width` | $L(T(n)) \le L(n) - 1 \land \nu_2(T(n)+1) \le L(n) - 1$ | $n \equiv 5 \pmod 8$ | Proved (`Nat`) |
| `pin_exit_contracts_width` | $L(T^j(y)) \le L(y) - 1 \lor T^j(y) \equiv 3,7 \pmod 8$ ($j \le 3$) | $y \equiv 1,5 \pmod 8,\ y > 1$ | Proved (`Nat`) |
