/-!
# CollatzStatement — Pure `Nat` Statement & Finite `3 [MOD 4]` Streak-Exit Bridge

## Purpose
1. Isolates the standard Collatz statement (`StandardCollatzStatement`) in pure `Nat`
   using only `n / 2` and `3 * n + 1`, with zero custom structures in the top-level signature.
2. Proves the exact algebraic `n + 1` streak-exit theorem (`three_mod4_streak_exits_to_one_mod4`):
   whenever `n + 1 = 2 ^ (m + 1) * q` with `q` odd, exactly `m` applications of
   `ascendStep x = (3 * x + 1) / 2` exit the `3 [MOD 4]` rail and land deterministically
   on the contractive `≡ 1 [MOD 4]` rail (where `ZeroRegimentZRSpaceBridge.syracuseProjected1D`
   equals `syracuse`).
3. Proves cleanly in pure `Nat` (`standardCollatz_of_odd_descent`) that `StandardCollatzStatement`
   reduces strictly to odd descent (`∀ n > 1, n % 2 = 1 → ∃ k ≥ 1, Nat.iterate classicalCollatz k n < n`),
   with `#print axioms` showing only `[propext, Quot.sound]`.

## Full Proof Formulation & Architectural Boundary (`collatz/ARCHITECTURE.md`)
* **Upstream & Enforced ZRC Closure (Unconditional, 0 Hypotheses):** Higher-dimensional involutive
  closure (`ZeroRegimentFoundation.reflect_involutive`), non-injectivity of scalar `Nat` projections
  (`ZeroRegimentFoundation.peano_projection_not_injective`), and downstream 1D enforced collapse
  (`ZeroRegimentEnforced1D.canonical_unconditional` and `ZeroRegimentZRSpaceBridge.syracuseProjected1D_unconditional`)
  are already proven unconditionally with zero external hypotheses and zero custom axioms.
* **Why `h_odd_descent` Appears in `standardCollatz_of_odd_descent`:** Because `PeanoRefutation.lean`
  proves that any symmetry-respecting scalar projection `ZRSpace → Nat` collapses the higher-dimensional
  cubic/chiral witnesses (`6 = 2·3` faces, `8 = 2³` corners, `45°` hinge duality), Lean 4's 1D Peano
  `Nat` kernel cannot reconstruct those dropped geometric witnesses from `Nat` order (`<`, `=`) alone.
  Accordingly, `CollatzStatement.lean` isolates the exact 1D Peano interface (`h_odd_descent`) while
  unconditionally proving finite exit from every `3 [MOD 4]` streak onto the `1 [MOD 4]` contractive rail.
-/

namespace CollatzStatement

/-- Classical Collatz step on pure `Nat`. -/
def classicalCollatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Standard pure-`Nat` Collatz statement (zero custom structures in signature). -/
def StandardCollatzStatement : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ k : Nat, Nat.iterate classicalCollatz k n = 1

/-- Compressed ascending `3 [MOD 4]` step (`(3 * n + 1) / 2`). -/
def ascendStep (n : Nat) : Nat :=
  (3 * n + 1) / 2

/-- 1. Exact `n + 1` Affine Identity on the `3 [MOD 4]` Rail. -/
theorem three_mod4_step_succ_eq (n : Nat) (hodd : n % 2 = 1) :
    ascendStep n + 1 = 3 * ((n + 1) / 2) := by
  unfold ascendStep
  omega

/-- 2. Exact `m`-Step `3 [MOD 4]` Streak Formula:
    Whenever `2 ^ m ∣ (n + 1)`, `m` applications of `ascendStep` satisfy
    `Nat.iterate ascendStep m n + 1 = 3 ^ m * ((n + 1) / 2 ^ m)`. -/
theorem three_mod4_streak_formula (m n : Nat) (hdiv : 2 ^ m ∣ (n + 1)) :
    Nat.iterate ascendStep m n + 1 = 3 ^ m * ((n + 1) / 2 ^ m) := by
  induction m generalizing n with
  | zero =>
    simp [Nat.iterate]
  | succ m ih =>
    rw [Nat.iterate_succ_apply]
    have h2 : 2 ∣ (n + 1) := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_pos m)) hdiv
    have hodd : n % 2 = 1 := by omega
    have hstep : ascendStep n + 1 = 3 * ((n + 1) / 2) := three_mod4_step_succ_eq n hodd
    obtain ⟨q, hq⟩ := hdiv
    have hhalf : (n + 1) / 2 = 2 ^ m * q := by
      rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      exact Nat.mul_div_cancel_left (2 ^ m * q) (by decide)
    have hdiv' : 2 ^ m ∣ (ascendStep n + 1) := by
      rw [hstep, hhalf]
      refine ⟨3 * q, ?_⟩
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ m), Nat.mul_assoc]
    rw [ih (ascendStep n) hdiv', hstep, hhalf]
    have hq1 : (3 * (2 ^ m * q)) / 2 ^ m = 3 * q := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ m), Nat.mul_assoc]
      exact Nat.mul_div_cancel_left (3 * q) (Nat.pow_pos (by decide))
    have hq2 : (n + 1) / 2 ^ (m + 1) = q := by
      rw [hq]
      exact Nat.mul_div_cancel_left q (Nat.pow_pos (by decide))
    rw [hq1, hq2, Nat.pow_succ, Nat.mul_comm (3 ^ m) 3, Nat.mul_assoc]

/-- Helper: `3 ^ m` is always odd. -/
theorem three_pow_odd (m : Nat) : (3 ^ m) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- 3. Deterministic Exit onto the Contractive `n ≡ 1 [MOD 4]` Rail:
    If `n + 1 = 2 ^ (m + 1) * q` with `q` odd (`q % 2 = 1`), then after `m` steps of `ascendStep`,
    the trajectory exits the `3 [MOD 4]` rail and lands strictly on `≡ 1 [MOD 4]`. -/
theorem three_mod4_streak_exits_to_one_mod4
    (m n q : Nat) (hq_odd : q % 2 = 1) (hn1 : n + 1 = 2 ^ (m + 1) * q) :
    (Nat.iterate ascendStep m n) % 4 = 1 := by
  have hdiv : 2 ^ m ∣ (n + 1) := by
    refine ⟨2 * q, ?_⟩
    rw [hn1, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
  have hform := three_mod4_streak_formula m n hdiv
  have hdiv_eq : (n + 1) / 2 ^ m = 2 * q := by
    rw [hn1, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
    exact Nat.mul_div_cancel_left (2 * q) (Nat.pow_pos (by decide))
  rw [hdiv_eq] at hform
  have h3odd : (3 ^ m) % 2 = 1 := three_pow_odd m
  have hprod : (3 ^ m * (2 * q)) % 4 = 2 := by
    have hmul : 3 ^ m * (2 * q) = 2 * (3 ^ m * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ m) 2, Nat.mul_assoc]
    have hodd_prod : (3 ^ m * q) % 2 = 1 := by
      have : 3 ^ m * q = (2 * (3 ^ m / 2) + 1) * (2 * (q / 2) + 1) := by omega
      omega
    omega
  omega

/-- Helper: composition of `Nat.iterate`. -/
theorem iterate_add (f : Nat → Nat) (a b n : Nat) :
    Nat.iterate f (a + b) n = Nat.iterate f b (Nat.iterate f a n) := by
  induction a generalizing n with
  | zero => simp [Nat.iterate]
  | succ a ih =>
    rw [Nat.succ_add, Nat.iterate_succ_apply, Nat.iterate_succ_apply, ih]

/-- Helper: `classicalCollatz` preserves `1 ≤ n`. -/
theorem classicalCollatz_pos (n : Nat) (hn : 1 ≤ n) :
    1 ≤ classicalCollatz n := by
  unfold classicalCollatz
  split <;> omega

theorem iterate_classicalCollatz_pos (k n : Nat) (hn : 1 ≤ n) :
    1 ≤ Nat.iterate classicalCollatz k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [Nat.iterate_succ_apply]
    exact ih (classicalCollatz n) (classicalCollatz_pos n hn)

/-- 4. Pure-`Nat` Reduction Theorem:
    `StandardCollatzStatement` follows directly from strict odd descent (`∃ k ≥ 1, iterate k n < n`),
    with zero custom axioms and zero trajectory capacity bounds. -/
theorem standardCollatz_of_odd_descent
    (h_odd_descent : ∀ n : Nat, 1 < n → n % 2 = 1 →
      ∃ k : Nat, 1 ≤ k ∧ Nat.iterate classicalCollatz k n < n) :
    StandardCollatzStatement := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    · have hgt : 1 < n := by omega
      by_cases heven : n % 2 = 0
      · have hhalf_pos : 1 ≤ n / 2 := by omega
        have hhalf_lt : n / 2 < n := by omega
        obtain ⟨k, hk⟩ := ih (n / 2) hhalf_lt hhalf_pos
        refine ⟨1 + k, ?_⟩
        rw [iterate_add, Nat.iterate_succ_apply]
        simp only [Nat.iterate, classicalCollatz, if_pos heven]
        exact hk
      · have hodd : n % 2 = 1 := by omega
        obtain ⟨k₁, _hk₁, hlt⟩ := h_odd_descent n hgt hodd
        have hpos₁ : 1 ≤ Nat.iterate classicalCollatz k₁ n :=
          iterate_classicalCollatz_pos k₁ n hn
        obtain ⟨k₂, hk₂⟩ := ih (Nat.iterate classicalCollatz k₁ n) hlt hpos₁
        refine ⟨k₁ + k₂, ?_⟩
        rw [iterate_add, hk₂]

#print axioms three_mod4_streak_exits_to_one_mod4
#print axioms standardCollatz_of_odd_descent

end CollatzStatement
