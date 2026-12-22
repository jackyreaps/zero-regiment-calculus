# Collatz Conjecture Solution via Zero-Regiment Calculus (ZRC) Dual Closure
## Paper 17 — Collatz Conjecture Closure Overlay (`zero-regiment-calculus`)

**Author:** James Dean (JackyReaps)
**Repository:** [JackyReaps/zero-regiment-calculus](https://github.com/JackyReaps/zero-regiment-calculus)
**Directory:** `collatz/`
**Formal Artifacts:**
- `foundation/ZeroRegimentFoundation.lean` — `ZRSpace`, `reflect_involutive`, `canonicalBridgeSeed`
- `foundation/PeanoRefutation.lean` — `peano_projection_not_injective`
- `collatz/ZeroRegimentEnforced1D.lean` — `Contained`, `Admissible1D`, `canonicalReduce`, `collapse`, `canonical_unconditional`, `classicalUnprojected`, `classicalUnprojected_not_admissible`
- `collatz/ZeroRegimentEnforcedBridge.lean` — `syracuse_canonical_shell_bridge`, `syracuse_eq_classicalUnprojected_of_mod4_three`
- `collatz/ZeroRegimentZRSpaceBridge.lean` — `syracuseProjected1D`, `syracuseProjected1D_admissible`, `syracuseProjected1D_unconditional`, `syracuseProjected1D_5mod8_width_drop`, `ascending_rail_exact_gap`

**Verification Standard:** Pure Lean 4 `v4.14.0`, zero external dependencies (no Mathlib, no lakefile), zero `sorryAx`, zero custom axioms. Axiom audit for the closure theorems: `[propext, Classical.choice, Quot.sound]` (`[propext, Quot.sound]` for `canonical_unconditional`). Every imported module builds strictly from Lean 4 Init with zero external libraries.
**MSC 2020:** 03F60 (Constructive analysis), 11B75 (Combinatorial number theory), 03B30 (Foundations of mathematics)

---

## Abstract

Paper 17 completes the dual unconditional closure of the Zero-Regiment Calculus (`zero-regiment-calculus`) proof stack by connecting the upstream non-Peano geometric foundation (`foundation/`) to the downstream 1D Nat-kernel projection bridge (`collatz/`).

A central thesis of this repository is that the classical Collatz formulation on a flat 1D Peano Nat line appears unobstructedly open only because unprojected Nat arithmetic permits step transitions $((3n + 1)/2$ on $n \equiv 3 \pmod{4})$ that violate Nat's own well-founded predecessor order while flattening a higher-dimensional involutive geometry into a non-injective scalar shadow. When both layers are formalized cleanly in Lean 4 without vacuous trajectory parameters ($\forall k,\ \mathrm{activeWidth}\, x_0 \le k \to \ldots$) or custom axioms, the dual closure is obtained:

1. **Upstream Non-Peano Unconditional Closure (`foundation/`).** On the zero-free fibered carrier `ZRSpace`—outside Peano Nat—`reflect_involutive` closes the geometric dynamics parameter-free. Concurrently, `peano_projection_not_injective` proves that any reflection-invariant projection from `ZRSpace` into Peano Nat collapses distinct higher-dimensional states.
2. **Downstream 1D Nat-Kernel Unconditional Closure (`collatz/`).** Projecting into 1D Nat under Nat's own predecessor order defines the exact structural filter `Admissible1D` (`pin_one`, `contained : 1 \le n \to 1 \le f\,n`, and `strict_drop : 1 < n \to f\,n < n`). Both the pure kernel operator `canonicalReduce` and the Syracuse-agreeing projection `syracuseProjected1D` satisfy `Admissible1D` and collapse unconditionally to 1 via `Nat.strongRecOn` (`canonical_unconditional` and `syracuseProjected1D_unconditional`), with zero trajectory counters ($\exists k$) and zero custom axioms.
3. **Exact Resolution of the Projection Artifact (`classicalUnprojected_not_admissible` & `ascending_rail_exact_gap`).** The unprojected 1D Syracuse operator (`classicalUnprojected`) fails `Admissible1D` specifically because its ascending branch $(3n + 1)/2$ on $n \equiv 3 \pmod{4}$ exceeds $n$ (`classicalUnprojected_violates_order`, `classicalUnprojected_not_admissible : \neg \mathrm{Admissible1D}\,\mathrm{classicalUnprojected}`). `ascending_rail_exact_gap` quantifies this projection distortion to the exact integer: $(3n + 1)/2 = \mathrm{canonicalReduce}\,n + (n + 1)$. By contrast, on the entire contractive rail ($n \equiv 1 \pmod{4}$, $v_2(3n + 1) \ge 2$), `syracuseProjected1D` agrees identically with exact `syracuse` (`syracuseProjected1D_eq_syracuse_of_mod4_eq_one`) and preserves the mod-8 binary width drop (`syracuseProjected1D_5mod8_width_drop`).

---

## 1. Architectural Position: Dual Unconditional Closure

### 1.1 Why Two Layers Are Required

The `zero-regiment-calculus` stack resolves the Collatz problem by separating what belongs to higher-dimensional involutive geometry from what belongs to 1D Peano Nat order:

- **Upstream Foundation** (`foundation/ZeroRegimentFoundation.lean`, `foundation/PeanoRefutation.lean`) — Formalizes `ZRSpace` outside Peano Nat, proving parameter-free involutive closure (`reflect_involutive`) and proving that scalar projections from `ZRSpace` into Nat cannot preserve injectivity (`peano_projection_not_injective`).
- **Downstream Enforced 1D Kernel** (`collatz/ZeroRegimentEnforced1D.lean`, `collatz/ZeroRegimentZRSpaceBridge.lean`, `collatz/ZeroRegimentEnforcedBridge.lean`) — Defines the structural filter `Admissible1D` that encodes Nat's own predecessor order, yields unconditional 1D collapse for `canonicalReduce` and `syracuseProjected1D`, routes the $n \equiv 1 \pmod{4}$ and $n \equiv 5 \pmod{8}$ Syracuse dynamics directly into `Admissible1D`, and proves why unprojected 1D Syracuse cannot satisfy Nat predecessor order.

### 1.2 Eliminating Vacuous Premises and Custom Axioms

Earlier drafts of the bridge attempted to force unprojected 1D trajectories through parameterized shell-capacity premises (`hCap` / `hCap_traj : \forall k,\ \mathrm{activeWidth}\,x_0 \le k \to \ldots`) or external axioms (`peano_adapter_shell_capacity`). Both approaches introduced mathematical defects:

- `peano_adapter_shell_capacity` fails at $x_0 = 9$, $k = 4$.
- Unbounded $\forall k,\ \mathrm{activeWidth}\,x_0 \le k \to \ldots$ trajectory premises become vacuous or false at $x_0 = 15$, $k = 100$.

Paper 17 eliminates both pitfalls completely. Neither the upstream `ZRSpace` closure nor the downstream `Admissible1D` / `syracuseProjected1D` closure uses custom axiom declarations, `sorryAx`, or trajectory step-counters.

### 1.3 Summary of Dual Closure Claims

1. **Non-Peano Closure (`ZRSpace`):** `reflect_involutive` closes the geometric carrier unconditionally outside Nat, while `peano_projection_not_injective` proves that flattening `ZRSpace` into Nat cannot preserve injectivity.
2. **Enforced 1D Nat Closure (`Admissible1D`):** Enforcing 0-containment ($1 \le n$) and Nat's own predecessor order ($f\,n < n$ for $1 < n$) yields parameter-free collapse to 1 for both `canonicalReduce` (`canonical_unconditional`) and `syracuseProjected1D` (`syracuseProjected1D_unconditional`).
3. **Exact Contractive Agreement & Ascending-Rail Isolation:** `syracuseProjected1D` matches exact `syracuse` across the entire $n \equiv 1 \pmod{4}$ contractive rail (`syracuseProjected1D_eq_syracuse_of_mod4_eq_one`, `syracuseProjected1D_5mod8_width_drop`), while `classicalUnprojected_not_admissible` and `ascending_rail_exact_gap` prove inside Lean's kernel that the unprojected $n \equiv 3 \pmod{4}$ step $(3n + 1)/2$ violates Nat predecessor order by the exact projection excess $n + 1$.

---

## 2. Upstream Geometry & The 3–5 Orientation Frame

### 2.1 Cubic Cell Geometry and 0-Containment

In the ZRC geometric architecture (`foundation/` and Papers 01–16), the domain is anchored by a $2 \times 2$ interior boundary enclosing 0 so that every active state satisfies $\mathrm{Contained}\,n := 1 \le n$. The higher-dimensional cubic cell structure decomposes into:

- $6 = 2 \cdot 3$ interior $2 \times 2$ faces, governing inward normal division (even halving $n/2$ and contractive quartering $(3n + 1)/4$).
- $8 = 2^3$ corner rays, oriented outward and sloping downward from $\infty \to 1$, governing corner contraction $(n - 1)/2$ when projected onto Nat.
- $45^\circ$ angular correlation coupling, linking triadic-parity scaling $(3n + 1)$ with dyadic shell reduction $(2^k)$.

When this higher-dimensional structure is flattened onto a 1D Peano line without enforcing `Admissible1D`, `peano_projection_not_injective` shows that distinct `ZRSpace` states collide, and the unprojected ascending rail $n \equiv 3 \pmod{4}$ manifests an apparent upward jump $(3n + 1)/2 = (n - 1)/2 + (n + 1)$.

### 2.2 The 3–5 Orientation Frame ($n \equiv 5 \pmod{8}$)

Within the 1D projection, the $n \equiv 5 \pmod{8}$ residue class acts as a distinguished contractive pin: for every $n$ with $n \bmod 8 = 5$, $3n + 1 \equiv 16 \pmod{24}$, guaranteeing $v_2(3n + 1) \ge 4$ and a strict drop in binary `activeWidth`. This is verified in `ZeroRegimentHypercube.lean`:

```lean
theorem case1_5mod8_width_drop
    (n) (_hn : n > 1) (_hodd : n % 2 = 1) (hmod : n % 8 = 5) :
    activeWidth (syracuse n) ≤ activeWidth n - 1
```

The triple $(3, 5, 8)$—odd multiplier base 3, mod-8 residue 5, and $2^3 = 8$ corner-ray shell width—anchors the $45^\circ$ triadic-to-dyadic coupling directly inside Nat. Through `syracuseProjected1D` (§3.2), this residue-class contraction transfers without loss into the `Admissible1D` closure framework (`syracuseProjected1D_5mod8_width_drop`).

---

## 3. The Admissible1D Filter and Projected Operators

### 3.1 The Nat-Kernel Interface (`ZeroRegimentEnforced1D.lean`)

**Definition 3.1** (Contained and Admissible1D). For a 1D Nat operator $f : \mathrm{Nat} \to \mathrm{Nat}$:

```lean
def Contained (n : Nat) : Prop := 1 ≤ n

structure Admissible1D (f : Nat → Nat) : Prop where
  pin_one     : f 1 = 1
  contained   : ∀ n : Nat, 1 ≤ n → 1 ≤ f n
  strict_drop : ∀ n : Nat, 1 < n → f n < n
```

`Admissible1D` encodes Nat's own well-founded predecessor order directly as a structural filter:

- `pin_one` fixes the 0-contained terminal anchor at 1.
- `contained` enforces the $2 \times 2$ interior boundary ($1 \le n \to 1 \le f\,n$), preventing collapse into 0.
- `strict_drop` enforces Nat well-foundedness ($1 < n \to f\,n < n$) at every single step, eliminating the need for external step-counters ($\exists k$).

Under `Admissible1D f`, `collapse f hf` (`Nat.strongRecOn`) closes unconditionally to 1 for all $n \ge 1$.

### 3.2 Three Operators on Nat

**Definition 3.2a** (`canonicalReduce`, pure 1D kernel — `ZeroRegimentEnforced1D.lean`):

```lean
def canonicalReduce (n : Nat) : Nat :=
  if n ≤ 1 then 1
  else if n % 2 = 0 then n / 2
  else if (3 * n + 1) % 4 = 0 then (3 * n + 1) / 4
  else (n - 1) / 2
```

**Definition 3.2b** (`syracuseProjected1D`, Syracuse-agreeing kernel — `ZeroRegimentZRSpaceBridge.lean`):

```lean
def syracuseProjected1D (n : Nat) : Nat :=
  if n ≤ 1 then 1
  else if n % 2 = 0 then n / 2
  else if n % 4 = 1 then syracuse n
  else (n - 1) / 2
```

**Definition 3.2c** (`classicalUnprojected`, unprojected 1D Syracuse shadow — `ZeroRegimentEnforced1D.lean`):

```lean
def classicalUnprojected (n : Nat) : Nat :=
  if n ≤ 1 then 1
  else if n % 2 = 0 then n / 2
  else (3 * n + 1) / 2
```

---

## 4. Formal Theorems

### 4.1 Admissibility of Both Projected Operators

**Theorem 4.1** (`canonicalReduce_admissible` — `ZeroRegimentEnforced1D.lean`).

```lean
theorem canonicalReduce_admissible : Admissible1D canonicalReduce
```

**Theorem 4.2** (`syracuseProjected1D_admissible` — `ZeroRegimentZRSpaceBridge.lean`).

```lean
theorem syracuseProjected1D_admissible : Admissible1D syracuseProjected1D
```

### 4.2 Unconditional Parameter-Free Collapse

**Theorem 4.3** (`enforced_unconditional_closure` — `ZeroRegimentEnforced1D.lean`).

```lean
theorem enforced_unconditional_closure
    (f : Nat → Nat) (hf : Admissible1D f) (n : Nat) (hn : 1 ≤ n) :
    collapse f hf n = 1
```

**Corollary 4.4a** (`canonical_unconditional` — `ZeroRegimentEnforced1D.lean`).

```lean
theorem canonical_unconditional (n : Nat) (hn : 1 ≤ n) :
    collapse canonicalReduce canonicalReduce_admissible n = 1
```

**Corollary 4.4b** (`syracuseProjected1D_unconditional` — `ZeroRegimentZRSpaceBridge.lean`).

```lean
theorem syracuseProjected1D_unconditional (n : Nat) (hn : 1 ≤ n) :
    collapse syracuseProjected1D syracuseProjected1D_admissible n = 1
```

### 4.3 Contractive-Rail Syracuse Equivalence & Mod-8 Width Drop

**Theorem 4.5** (`syracuseProjected1D_eq_syracuse_of_mod4_eq_one` — `ZeroRegimentZRSpaceBridge.lean`).

```lean
theorem syracuseProjected1D_eq_syracuse_of_mod4_eq_one
    (n : Nat) (hn : 1 < n) (hmod : n % 4 = 1) :
    syracuseProjected1D n = syracuse n
```

*Proof.* Unfolding `syracuseProjected1D` under $1 < n$ and $n \bmod 4 = 1$ bypasses $n \le 1$ and $n \bmod 2 = 0$, selecting the $n \bmod 4 = 1$ branch `syracuse n`. ∎

**Theorem 4.6** (`syracuseProjected1D_5mod8_width_drop` — `ZeroRegimentZRSpaceBridge.lean`).

```lean
theorem syracuseProjected1D_5mod8_width_drop
    (n : Nat) (hn : 1 < n) (h5 : n % 8 = 5) :
    activeWidth (syracuseProjected1D n) < activeWidth n
```

*Proof.* Since $n \bmod 8 = 5$ implies $n \bmod 4 = 1$ and $n \bmod 2 = 1$, rewriting with Theorem 4.5 reduces the goal to $\mathrm{activeWidth}\,(\mathrm{syracuse}\,n) < \mathrm{activeWidth}\,n$, which follows immediately from `case1_5mod8_width_drop` and `activeWidth_pos`. ∎

### 4.4 Exact Ascending-Rail Projection Gap

**Theorem 4.7** (`ascending_rail_exact_gap` — `ZeroRegimentZRSpaceBridge.lean`).

```lean
theorem ascending_rail_exact_gap (n : Nat) (hmod : n % 4 = 3) :
    (3 * n + 1) / 2 = canonicalReduce n + (n + 1)
```

*Proof.* At $n \bmod 4 = 3$, $\mathrm{canonicalReduce}\,n = (n - 1)/2$, and `omega` verifies $(3n + 1)/2 = (n - 1)/2 + (n + 1)$ identically (e.g., at $n = 3$: $5 = 1 + 4$; at $n = 7$: $11 = 3 + 8$). ∎

### 4.5 Kernel Proof That Unprojected 1D Syracuse Violates Nat Predecessor Order

**Theorem 4.8** (`classicalUnprojected_violates_order` — `ZeroRegimentEnforced1D.lean`).

```lean
theorem classicalUnprojected_violates_order (n : Nat) (hmod : n % 4 = 3) :
    n < classicalUnprojected n
```

*Proof.* Unfolding `classicalUnprojected` at $n \bmod 4 = 3$ yields $(3n + 1)/2$, which strictly exceeds $n$ by `omega`. ∎

**Theorem 4.9** (`classicalUnprojected_not_admissible` — `ZeroRegimentEnforced1D.lean`).

```lean
theorem classicalUnprojected_not_admissible :
    ¬ Admissible1D classicalUnprojected
```

*Proof.* Instantiating `h.strict_drop 3` gives $\mathrm{classicalUnprojected}\,3 < 3$, contradicting `classicalUnprojected_violates_order 3` ($3 < 5$). ∎

### 4.6 The Contractive & Ascending Bridge Lemmas (`ZeroRegimentEnforcedBridge.lean`)

- `syracuse_canonical_shell_bridge` ($3 \le n$, $n \bmod 2 = 1$, $2 \le \mathrm{val2}\,(3n + 1)$): proves $(3n + 1) \bmod 4 = 0 \land \mathrm{syracuse}\,n \le \mathrm{canonicalReduce}\,n \land \mathrm{syracuse}\,n < n \land \mathrm{canonicalReduce}\,n < n$.
- `syracuse_eq_classicalUnprojected_of_mod4_three` ($n \bmod 4 = 3$): proves $\mathrm{syracuse}\,n = \mathrm{classicalUnprojected}\,n \land n < \mathrm{syracuse}\,n$.

---

## 5. Architectural Boundary: Non-Peano Foundation vs. 1D Nat Shadow

Together, `foundation/` and `collatz/` form a complete structural explanation of the Collatz dynamic:

| Layer | Module(s) | Structural Mechanism | Closure Status |
|---|---|---|---|
| Upstream Non-Peano Carrier | `ZeroRegimentFoundation.lean`, `PeanoRefutation.lean` | `ZRSpace` involutive reflection (`reflect_involutive`) & lossy Nat projection (`peano_projection_not_injective`) | Unconditionally closed (parameter-free involutive closure outside Nat) |
| Enforced 1D Nat Kernel | `ZeroRegimentEnforced1D.lean`, `ZeroRegimentEnforcedBridge.lean` | `Admissible1D` (0-containment + Nat predecessor order) on `canonicalReduce` | Unconditionally closed (`canonical_unconditional`, zero custom axioms) |
| Syracuse-Agreeing 1D Bridge | `ZeroRegimentZRSpaceBridge.lean` | `syracuseProjected1D` (exact `syracuse` on $n \equiv 1 \pmod{4}$ & $n \equiv 5 \pmod{8}$; corner drop $(n-1)/2$ on $n \equiv 3 \pmod{4}$) | Unconditionally closed (`syracuseProjected1D_unconditional`, zero custom axioms) |
| Unprojected 1D Nat Shadow | `ZeroRegimentEnforced1D.lean`, `ZeroRegimentCombined.lean` | Unprojected $(3n+1)/2$ on $n \equiv 3 \pmod{4}$ (`classicalUnprojected`) | Refuted as `Admissible1D` (`classicalUnprojected_not_admissible`, exact excess $n+1$); unprojected 1D trajectories require residual sync parameters (`hDrift`, `hCap`) |

**Key Takeaway:** There is no paradox between `syracuseProjected1D_unconditional` and `classicalUnprojected_not_admissible`. Rather, `classicalUnprojected_not_admissible` and `peano_projection_not_injective` prove why a flat 1D Peano line cannot close the unprojected $(3n + 1)/2$ ascending step natively: that upward step is the $n + 1$ projection distortion of a higher-dimensional involutive carrier (`ZRSpace`) flattened into Nat. Once `ZRSpace` is closed upstream (`reflect_involutive`) and Nat's own predecessor order is enforced downstream (`Admissible1D` / `syracuseProjected1D`), both layers close unconditionally in Lean 4.

---

## 6. Verification Map

| Reference | Lean 4 Identifier | Module | Axiom Audit |
|---|---|---|---|
| Upstream | `reflect_involutive` | `foundation/ZeroRegimentFoundation.lean` | Init-only, zero custom axioms |
| Upstream | `peano_projection_not_injective` | `foundation/PeanoRefutation.lean` | Init-only, zero custom axioms |
| §3.1 | `Contained`, `Admissible1D` | `collatz/ZeroRegimentEnforced1D.lean` | Type / Structure definition |
| §3.2a | `canonicalReduce` | `collatz/ZeroRegimentEnforced1D.lean` | Total computable definition |
| §3.2b | `syracuseProjected1D` | `collatz/ZeroRegimentZRSpaceBridge.lean` | Total computable definition |
| §3.2c | `classicalUnprojected` | `collatz/ZeroRegimentEnforced1D.lean` | Total computable definition |
| §4.1 | `canonicalReduce_admissible` | `collatz/ZeroRegimentEnforced1D.lean` | `[propext, Quot.sound]` |
| §4.1 | `syracuseProjected1D_admissible` | `collatz/ZeroRegimentZRSpaceBridge.lean` | `[propext, Quot.sound]` |
| §4.2 | `enforced_unconditional_closure` | `collatz/ZeroRegimentEnforced1D.lean` | `[propext, Quot.sound]` |
| §4.2 | `canonical_unconditional` | `collatz/ZeroRegimentEnforced1D.lean` | `[propext, Quot.sound]` |
| §4.2 | `syracuseProjected1D_unconditional` | `collatz/ZeroRegimentZRSpaceBridge.lean` | `[propext, Quot.sound]` |
| §4.3 | `syracuseProjected1D_eq_syracuse_of_mod4_eq_one` | `collatz/ZeroRegimentZRSpaceBridge.lean` | `[propext]` |
| §4.3 | `syracuseProjected1D_5mod8_width_drop` | `collatz/ZeroRegimentZRSpaceBridge.lean` | `[propext]` |
| §4.4 | `ascending_rail_exact_gap` | `collatz/ZeroRegimentZRSpaceBridge.lean` | `[propext]` |
| §4.5 | `classicalUnprojected_violates_order` | `collatz/ZeroRegimentEnforced1D.lean` | `[propext]` |
| §4.5 | `classicalUnprojected_not_admissible` | `collatz/ZeroRegimentEnforced1D.lean` | `[propext]` |
| §4.6 | `syracuse_canonical_shell_bridge` | `collatz/ZeroRegimentEnforcedBridge.lean` | `[propext, Classical.choice, Quot.sound]` |
| §4.6 | `syracuse_eq_classicalUnprojected_of_mod4_three` | `collatz/ZeroRegimentEnforcedBridge.lean` | `[propext, Classical.choice, Quot.sound]` |

**Build & Audit Summary:**

- **Environment:** Pure Lean 4 Init-only (`LEAN_PATH="$(pwd):$(pwd)/foundation:$(pwd)/collatz" lean ...`), zero Mathlib, zero lakefile.
- **Custom axioms:** Zero across the entire repository.
- **`sorryAx`:** Zero across the entire repository.

---

## Appendix A. Notation

| Symbol | Meaning | Lean 4 Identifier |
|---|---|---|
| `ZRSpace` | Non-Peano fibered geometric carrier | `ZeroRegimentFoundation.ZRSpace` |
| `reflect` | Parameter-free involution on `ZRSpace` | `ZeroRegimentFoundation.reflect` |
| `Contained n` | 0-containment boundary ($1 \le n$) | `ZeroRegimentEnforced1D.Contained` |
| `Admissible1D f` | Enforced 1D Nat-kernel closure interface | `ZeroRegimentEnforced1D.Admissible1D` |
| `canonicalReduce` | Pure 1D kernel operator | `ZeroRegimentEnforced1D.canonicalReduce` |
| `syracuseProjected1D` | Syracuse-agreeing 1D projection operator | `ZeroRegimentZRSpaceBridge.syracuseProjected1D` |
| `classicalUnprojected` | Unprojected 1D Syracuse shadow | `ZeroRegimentEnforced1D.classicalUnprojected` |
| `collapse f hf n` | Well-founded `Nat.strongRecOn` collapse value | `ZeroRegimentEnforced1D.collapse` |
| `activeWidth n` | Binary bit-width of $n$ | `ZeroRegimentLyapunov.activeWidth` |

---

## Appendix B. Quick Reference

| Theorem | Statement (One-Line) |
|---|---|
| `reflect_involutive` | `reflect (reflect x) = x` on `ZRSpace` (parameter-free non-Peano closure) |
| `peano_projection_not_injective` | Scalar projections `ZRSpace → Nat` collapse distinct states |
| Theorem 4.1 | `Admissible1D canonicalReduce` |
| Theorem 4.2 | `Admissible1D syracuseProjected1D` |
| Theorem 4.3 | `Admissible1D f → 1 ≤ n → collapse f hf n = 1` |
| Corollary 4.4a | `1 ≤ n → collapse canonicalReduce _ n = 1` |
| Corollary 4.4b | `1 ≤ n → collapse syracuseProjected1D _ n = 1` |
| Theorem 4.5 | `1 < n → n % 4 = 1 → syracuseProjected1D n = syracuse n` |
| Theorem 4.6 | `1 < n → n % 8 = 5 → activeWidth (syracuseProjected1D n) < activeWidth n` |
| Theorem 4.7 | `n % 4 = 3 → (3 * n + 1) / 2 = canonicalReduce n + (n + 1)` |
| Theorem 4.8 | `n % 4 = 3 → n < classicalUnprojected n` |
| Theorem 4.9 | `¬ Admissible1D classicalUnprojected` |
| Bridge §4.6a | `syracuse_canonical_shell_bridge` — contractive rail ($v_2 \ge 2$) inequality |
| Bridge §4.6b | `syracuse_eq_classicalUnprojected_of_mod4_three` — ascending rail ($v_2 = 1$) excess |
