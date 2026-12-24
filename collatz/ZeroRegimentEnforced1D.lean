/-
  collatz/ZeroRegimentEnforced1D.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Paper 17: Downstream 1D Nat-Kernel Bridge
  Axiom Audit Target: [propext, Quot.sound] (no sorryAx)
  Author: James Dean (JackyReaps)
-/

namespace ZeroRegimentEnforced1D

/-! ### Section 1 – 1D Proportional Shell Contraction -/

theorem flat_face_halving (n : Nat) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    1 ≤ n / 2 ∧ n / 2 < n := by
  omega

theorem prop_shell_contraction_div4 (n : Nat) (hn : 3 ≤ n) (hdiv4 : (3 * n + 1) % 4 = 0) :
    1 ≤ (3 * n + 1) / 4 ∧ (3 * n + 1) / 4 < n := by
  omega

theorem corner_rail_contraction (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    1 ≤ (n - 1) / 2 ∧ (n - 1) / 2 < n := by
  omega

/-! ### Section 2 – Admissible1D -/

structure Admissible1D (f : Nat → Nat) : Prop where
  pin_one     : f 1 = 1
  contained   : ∀ n : Nat, 1 ≤ n → 1 ≤ f n
  strict_drop : ∀ n : Nat, 1 < n → f n < n

/-! ### Section 3 – canonicalReduce -/

def canonicalReduce (n : Nat) : Nat :=
  if n ≤ 1 then
    1
  else if n % 2 = 0 then
    n / 2
  else if (3 * n + 1) % 4 = 0 then
    (3 * n + 1) / 4
  else
    (n - 1) / 2

theorem canonicalReduce_admissible : Admissible1D canonicalReduce where
  pin_one := by decide
  contained := by
    intro n hn
    unfold canonicalReduce
    split
    · omega
    · split
      · omega
      · split
        · omega
        · omega
  strict_drop := by
    intro n hgt1
    unfold canonicalReduce
    split
    · omega
    · split
      · exact (flat_face_halving n (by omega) (by omega)).2
      · split
        · exact (prop_shell_contraction_div4 n (by omega) (by omega)).2
        · exact (corner_rail_contraction n (by omega) (by omega)).2

/-! ### Section 4 – Unconditional collapse via strong induction (no strongRecOn_eq) -/

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterate f k (f n)

theorem iterate_zero (f : Nat → Nat) (n : Nat) : iterate f 0 n = n := rfl
theorem iterate_succ (f : Nat → Nat) (k n : Nat) :
    iterate f (k + 1) n = iterate f k (f n) := rfl

theorem admissible_reaches_one (f : Nat → Nat) (hf : Admissible1D f) :
    ∀ n : Nat, 1 ≤ n → ∃ k : Nat, iterate f k n = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hle1 : n ≤ 1
    · refine ⟨0, ?_⟩
      simp only [iterate_zero]
      omega
    · have hgt1 : 1 < n := by omega
      have hdrop : f n < n := hf.strict_drop n hgt1
      have hpos : 1 ≤ f n := hf.contained n hn
      obtain ⟨k, hk⟩ := ih (f n) hdrop hpos
      refine ⟨k + 1, ?_⟩
      rw [iterate_succ, hk]

theorem canonical_unconditional (n : Nat) (hn : 1 ≤ n) :
    ∃ k : Nat, iterate canonicalReduce k n = 1 :=
  admissible_reaches_one canonicalReduce canonicalReduce_admissible n hn

/-! ### Section 5 – Unprojected 1D is not admissible -/

def classicalUnprojected (n : Nat) : Nat :=
  if n ≤ 1 then 1
  else if n % 2 = 0 then n / 2
  else if (3 * n + 1) % 4 = 0 then (3 * n + 1) / 4
  else (3 * n + 1) / 2

theorem classicalUnprojected_violates_order (n : Nat) (hmod : n % 4 = 3) :
    n < classicalUnprojected n := by
  have hn1 : ¬ (n ≤ 1) := by omega
  have hodd : ¬ (n % 2 = 0) := by omega
  have hnot4 : ¬ ((3 * n + 1) % 4 = 0) := by omega
  unfold classicalUnprojected
  rw [if_neg hn1, if_neg hodd, if_neg hnot4]
  omega

theorem classicalUnprojected_not_admissible : ¬ Admissible1D classicalUnprojected := by
  intro hadm
  have hlt : classicalUnprojected 3 < 3 := hadm.strict_drop 3 (by decide)
  have hgt : 3 < classicalUnprojected 3 := classicalUnprojected_violates_order 3 (by decide)
  omega

#print axioms canonicalReduce_admissible
#print axioms admissible_reaches_one
#print axioms canonical_unconditional
#print axioms classicalUnprojected_not_admissible

end ZeroRegimentEnforced1D