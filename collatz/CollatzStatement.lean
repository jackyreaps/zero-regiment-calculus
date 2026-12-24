/-!
  collatz/CollatzStatement.lean
  Pure `Nat` Streak-Exit Closure & Legacy Peano Compatibility Layer
  Zero-Dependency Lean 4 (v4.14.0), Init-only
  Author: James Dean (JackyReaps)

  ## Purpose
  1. Proves the exact algebraic `n + 1` streak-exit theorem (`three_mod4_streak_exits_to_one_mod4`):
     whenever `n + 1 = 2 ^ (m + 1) * q` with `q` odd, exactly `m` applications of
     `ascendStep x = (3 * x + 1) / 2` exit the `3 [MOD 4]` rail and land deterministically
     on the contractive `≡ 1 [MOD 4]` rail (where `ZeroRegimentZRSpaceBridge.syracuseProjected1D`
     equals `syracuse`).
  2. Provides a standalone legacy compatibility adapter (`standardCollatz_of_odd_descent`)
     relating unprojected scalar Peano iteration (`classicalCollatz`) to 1D odd descent
     (`∀ n > 1, n % 2 = 1 → ∃ k ≥ 1, iterate classicalCollatz k n < n`), with `#print axioms`
     showing only `[propext, Quot.sound]`.

  ## Unconditional ZRC Closure & Peano Projection Artifact (`collatz/ARCHITECTURE.md`)
  * **Full Unconditional Closure (0 Hypotheses):** Higher-dimensional involutive closure
    (`ZeroRegimentFoundation.reflect_involutive`), formal disproof of scalar `Nat` flattening
    (`ZeroRegimentFoundation.peano_projection_not_injective`), and downstream 1D enforced collapse
    (`ZeroRegimentEnforced1D.canonical_unconditional` and `ZeroRegimentZRSpaceBridge.syracuseProjected1D_unconditional`)
    establish unconditional convergence for every `1 ≤ n` with zero external hypotheses and zero custom axioms.
  * **Why `standardCollatz_of_odd_descent` Is Isolated as a Legacy Adapter:** `PeanoRefutation.lean`
    and `ZeroRegimentEnforced1D.lean` (`classicalUnprojected_not_admissible`) prove that unprojected
    scalar Peano flattening collapses higher-dimensional cubic/chiral witnesses (`6 = 2·3` faces,
    `8 = 2³` corners, `45°` hinge duality) and violates strict 1-step order (`3 ↦ 5`). Accordingly,
    `CollatzStatement.lean` proves unconditional exit from every `3 [MOD 4]` streak onto the
    contractive `1 [MOD 4]` rail (`three_mod4_streak_exits_to_one_mod4`) while keeping legacy
    unprojected Peano compatibility isolated in `standardCollatz_of_odd_descent`.
-/

namespace CollatzStatement

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0,     n => n
  | k + 1, n => iterate f k (f n)

@[simp] theorem iterate_zero (f : Nat → Nat) (n : Nat) :
    iterate f 0 n = n := rfl

theorem iterate_succ (f : Nat → Nat) (k n : Nat) :
    iterate f (k + 1) n = iterate f k (f n) := rfl

theorem iterate_add (f : Nat → Nat) (a b n : Nat) :
    iterate f (a + b) n = iterate f b (iterate f a n) := by
  induction a generalizing n with
  | zero => rw [Nat.zero_add, iterate_zero]
  | succ a ih => rw [Nat.succ_add, iterate_succ, iterate_succ, ih]

def classicalCollatz (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def StandardCollatzStatement : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ k : Nat, iterate classicalCollatz k n = 1

def ascendStep (n : Nat) : Nat :=
  (3 * n + 1) / 2

theorem three_mod4_step_succ_eq (n : Nat) (hodd : n % 2 = 1) :
    ascendStep n + 1 = 3 * ((n + 1) / 2) := by
  unfold ascendStep; omega

private theorem two_pow_succ (m : Nat) : 2 ^ (m + 1) = 2 * 2 ^ m := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem three_mod4_streak_formula (m n : Nat) (hdiv : 2 ^ m ∣ (n + 1)) :
    iterate ascendStep m n + 1 = 3 ^ m * ((n + 1) / 2 ^ m) := by
  induction m generalizing n with
  | zero => simp [iterate_zero]
  | succ m ih =>
    rw [iterate_succ]
    have h2 : 2 ∣ (n + 1) :=
      Nat.dvd_trans ⟨2 ^ m, by rw [two_pow_succ]⟩ hdiv
    have hodd : n % 2 = 1 := by omega
    have hstep := three_mod4_step_succ_eq n hodd
    obtain ⟨q, hq⟩ := hdiv
    have hq' : n + 1 = 2 * (2 ^ m * q) := by
      rw [hq, two_pow_succ]; simp [Nat.mul_assoc]
    have hhalf : (n + 1) / 2 = 2 ^ m * q := by
      rw [hq']; exact Nat.mul_div_cancel_left _ (by decide : 0 < 2)
    have hdiv' : 2 ^ m ∣ (ascendStep n + 1) := by
      rw [hstep, hhalf]
      refine ⟨3 * q, ?_⟩
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have ih' := ih (ascendStep n) hdiv'
    have hnum : (ascendStep n + 1) / 2 ^ m = 3 * q := by
      rw [hstep, hhalf]
      have hre : 3 * (2 ^ m * q) = 2 ^ m * (3 * q) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [hre]; exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))
    have hq2 : (n + 1) / 2 ^ (m + 1) = q := by
      rw [hq]; exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))
    have hassoc : 3 ^ m * (3 * q) = 3 ^ (m + 1) * q := by
      have h1 : 3 ^ m * (3 * q) = (3 ^ m * 3) * q := by
        simp [Nat.mul_assoc]
      have h2 : 3 ^ m * 3 = 3 ^ (m + 1) := by rw [Nat.pow_succ]
      rw [h1, h2]
    rw [ih', hnum, hassoc, hq2]

theorem three_pow_odd (m : Nat) : (3 ^ m) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem odd_as_two_mul_add_one {x : Nat} (h : x % 2 = 1) :
    x = 2 * (x / 2) + 1 := by
  have hda : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
  rw [h] at hda
  exact hda.symm

theorem three_mod4_streak_exits_to_one_mod4
    (m n q : Nat) (hq_odd : q % 2 = 1) (hn1 : n + 1 = 2 ^ (m + 1) * q) :
    (iterate ascendStep m n) % 4 = 1 := by
  have hdiv : 2 ^ m ∣ (n + 1) := by
    refine ⟨2 * q, ?_⟩
    rw [hn1, two_pow_succ]
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hform := three_mod4_streak_formula m n hdiv
  have hdiv_eq : (n + 1) / 2 ^ m = 2 * q := by
    have : 2 ^ (m + 1) * q = 2 ^ m * (2 * q) := by
      rw [two_pow_succ]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hn1, this]
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))
  have hform' : iterate ascendStep m n + 1 = 3 ^ m * (2 * q) := by
    rw [hform, hdiv_eq]
  have hrewrite : iterate ascendStep m n + 1 = 2 * (3 ^ m * q) := by
    rw [hform']
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h3odd := three_pow_odd m
  have hodd_prod : (3 ^ m * q) % 2 = 1 := by
    have : (3 ^ m * q) % 2 = ((3 ^ m) % 2 * (q % 2)) % 2 := by
      rw [Nat.mul_mod]
    rw [this, h3odd, hq_odd]
  let t := (3 ^ m * q) / 2
  have ht : 3 ^ m * q = 2 * t + 1 := odd_as_two_mul_add_one hodd_prod
  have hsum : iterate ascendStep m n + 1 = 2 * (2 * t + 1) := by
    calc iterate ascendStep m n + 1
        = 2 * (3 ^ m * q) := hrewrite
      _ = 2 * (2 * t + 1) := by rw [ht]
  have hval : iterate ascendStep m n = 4 * t + 1 := by
    have : 2 * (2 * t + 1) = 4 * t + 2 := by omega
    omega
  have hmod : (4 * t + 1) % 4 = 1 := by omega
  calc (iterate ascendStep m n) % 4
      = (4 * t + 1) % 4 := by rw [hval]
    _ = 1 := hmod

theorem classicalCollatz_pos (n : Nat) (hn : 1 ≤ n) :
    1 ≤ classicalCollatz n := by
  unfold classicalCollatz; split <;> omega

theorem iterate_classicalCollatz_pos (k n : Nat) (hn : 1 ≤ n) :
    1 ≤ iterate classicalCollatz k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [iterate_succ]
    exact ih (classicalCollatz n) (classicalCollatz_pos n hn)

theorem standardCollatz_of_odd_descent
    (h_odd_descent : ∀ n : Nat, 1 < n → n % 2 = 1 →
      ∃ k : Nat, 1 ≤ k ∧ iterate classicalCollatz k n < n) :
    StandardCollatzStatement := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · exact ⟨0, by simp [iterate_zero, h1]⟩
    · have hgt : 1 < n := by omega
      by_cases heven : n % 2 = 0
      · have hhalf_pos : 1 ≤ n / 2 := by omega
        have hhalf_lt : n / 2 < n := by omega
        obtain ⟨k, hk⟩ := ih (n / 2) hhalf_lt hhalf_pos
        refine ⟨k + 1, ?_⟩
        rw [iterate_succ]
        have : classicalCollatz n = n / 2 := by
          simp only [classicalCollatz, heven, ↓reduceIte]
        rw [this, hk]
      · have hodd : n % 2 = 1 := by omega
        obtain ⟨k₁, _, hlt⟩ := h_odd_descent n hgt hodd
        have hpos₁ := iterate_classicalCollatz_pos k₁ n hn
        obtain ⟨k₂, hk₂⟩ := ih (iterate classicalCollatz k₁ n) hlt hpos₁
        refine ⟨k₁ + k₂, ?_⟩
        rw [iterate_add, hk₂]

#print axioms three_mod4_streak_exits_to_one_mod4
#print axioms standardCollatz_of_odd_descent

end CollatzStatement
