# ZRC Collatz Sector — Closure Document

**Entry point (machine):** [`ZRCClosure.lean`](../ZRCClosure.lean)  
**Architecture map:** [`collatz/ARCHITECTURE.md`](../collatz/ARCHITECTURE.md)  
**Toolchain:** Lean 4 `v4.14.0`, Init-only  

---

## 1. What “closed” means in ZRC

Zero-Regiment Calculus does **not** take unprojected 1D Peano iteration as the sole independent problem statement.

| Layer | Claim | Status in tree |
|-------|--------|----------------|
| **1. Geometric** | `ZRSpace` closes under reflection (`reflect_involutive`) | **Green** — axioms `[]` |
| **2. Projection disproof** | Symmetry-respecting `ZRSpace → Nat` is non-injective; chiral/cubic witnesses erase | **Green** — axioms `[]` |
| **3. Streak rail** | Ascending `3 (mod 4)` streaks exit to `1 (mod 4)` | **Green** — `[propext, Quot.sound]` |
| **4. Lift adapter** | Semi-conjugacy + fuel burn + parametric classical transport | **Green** (conclusions still parametric) |
| **5. Enforced / projected 1D** | `canonical_unconditional`, `syracuseProjected1D_unconditional` | **Not green yet** — do not claim |

**Thesis:** Once Layer 2 is proved, treating raw `StandardCollatzStatement` as the only target reopens a lossy shadow of the geometry. Primary closure is Layers 1–2 (and Layer 5 when green). Layers 3–4 support bridges; they do not redefine the foundation.

---

## 2. How to verify

```bash
cd zero-regiment-calculus
elan override set $(cat lean-toolchain)
LEAN_PATH="$(pwd)/foundation:$(pwd)/collatz" lean ZRCClosure.lean
```

Expected: exit code 0; `#print axioms` lines only `[]` or `[propext, Quot.sound]` for the checked declarations; zero `sorryAx` on those lines.

---

## 3. Layer details

### 3.1 Geometric closure (`foundation/ZeroRegimentFoundation.lean`)

- `reflect_involutive` — `reflect (reflect x) = x`
- `canonicalBridgeSeed_closed` — double reflection fixes the canonical seed  

Axiom audit: **empty**.

### 3.2 Peano projection disproof (`foundation/PeanoRefutation.lean`)

Under any `PeanoProjection` with `P.proj (reflect x) = P.proj x`:

- `peano_projection_not_injective` — projection not injective  
- `peano_collapses_cubic_duality` — primary/dual cells identify  
- `peano_erases_chiral_witness` / `peano_erases_cubic_witness` — no `Nat → Prop` separates pairs  
- `peano_witness_erasure_disproof` — combined form  

Axiom audit: **empty**.

### 3.3 Streak rail (`collatz/CollatzStatement.lean`)

- `three_mod4_streak_exits_to_one_mod4` — pure-Nat rail fact used by bridges  

Optional adapter: `standardCollatz_of_odd_descent` (still needs `h_odd_descent`).

### 3.4 Semi-conjugacy lift (`collatz/ZeroRegimentLift.lean`) — Appendix C of ARCHITECTURE

Machine-checked:

- Structural `val2` (`val2_of_odd`, `val2_two_mul`, `val2_three_mul`)
- `LiftedState`, `lift`, `proj`, `ZRStep`, `proj_iterate_commutes`
- `streakFuel_burns_on_three_mod4`, `streakFuel_burns_to_one_mod4`
- `syracuse_eq_proj_ZRStep_block`
- `standardCollatz_of_lifted_termination` — needs `h_zr_term`
- `standardCollatz_of_shell_confinement` — needs `hConfined` and `hNoCycle`
- `pigeonhole_bounded`, `hits_one_of_repeat`

Full narrative: **ARCHITECTURE.md Appendix C**.

---

## 4. What is deliberately not claimed here

1. **Zero-hypothesis** `∀ n ≥ 1, ∃ k, iterate classicalCollatz k n = 1`  
   — only under explicit adapter hypotheses (`h_odd_descent`, `h_zr_term`, or shell confinement + acyclicity).

2. **`canonical_unconditional` / `syracuseProjected1D_unconditional`**  
   — modules not green in the current tree (`strongRecOn` / dependency chain). Repair those files before adding them to `ZRCClosure.lean`.

3. **That classical reviewers must accept ZRC’s definition of the problem**  
   — the standoff is definitional: ZRC rejects unprojected 1D as the primary target; classical statements treat it as fixed. Both sides should state that explicitly.

---

## 5. Response to “reopening the problem”

Arguments that only cite missing classical `StandardCollatzStatement` without parameters, while ignoring `peano_projection_not_injective`, address a **different formal target** than Layers 1–2.  

Inside ZRC:

- Geometry closes (Layer 1).  
- Scalar folding is disproved as faithful (Layer 2).  
- Classical adapters exist and are honest about remaining hypotheses (Layer 4).  

That is the completed presentation of the closure claim for the **green** stack. Extending the claim to Layer 5 is a compile-and-audit task on `ZeroRegimentEnforced1D` / `ZeroRegimentZRSpaceBridge`, not a reason to discard Layers 1–2.

---

## 6. File map

| Path | Role |
|------|------|
| `ZRCClosure.lean` | Machine audit entry |
| `docs/ZRC_COLLATZ_CLOSURE.md` | This prose closure document |
| `collatz/ARCHITECTURE.md` | System map + Appendix C (Lift) |
| `foundation/ZeroRegimentFoundation.lean` | Layer 1 |
| `foundation/PeanoRefutation.lean` | Layer 2 |
| `collatz/CollatzStatement.lean` | Layer 3 + odd-descent adapter |
| `collatz/ZeroRegimentLift.lean` | Layer 4 |
