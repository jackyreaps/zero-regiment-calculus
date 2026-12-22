/-
  collatz/ZeroRegimentEnforced1D.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Paper 17: Downstream 1D Nat-Kernel Bridge
    • Section 1: 1D Proportional Shell Contraction
    • Section 2: Downstream Bridge Interface (`Admissible1D`)
    • Section 3: `canonicalReduce` & `canonicalReduce_admissible`
    • Section 4: `collapse`, `enforced_unconditional_closure`, `canonical_unconditional`
    • Section 5: `classicalUnprojected_not_admissible`
  Axiom Audit Target: [propext, Classical.choice, Quot.sound]
  Author: James Dean (JackyReaps)
-/

namespace ZeroRegimentEnforced1D

/-! ### Section 1 – 1D Proportional Shell Contraction -/

/-- Flat 2 × 2 Face Inward Halving -/
theorem flat_face_halving (n : Nat) (hn : 2 ≤ n) (heven : n % 2 = 0) :
    1 ≤ n / 2 ∧ n / 2 < n := by
  omega

/-- 45° Angular Coupling Contraction (`n ≡ 1 [MOD 4]` / `4 ∣ 3n + 1`) -/
theorem prop_shell_contraction_div4 (n : Nat) (hn : 3 ≤ n) (hdiv4 : (3 * n + 1) % 4 = 0) :
    1 ≤ (3 * n + 1) / 4 ∧ (3 * n + 1) / 4 < n := by
  omega

/-- Explicit `-1` Corner-Rail Projection (`n ≡ 3 [MOD 4]`) -/
theorem corner_rail_contraction (n : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    1 ≤ (n - 1) / 2 ∧ (n - 1) / 2 < n := by
  omega

/-! ### Section 2 – Downstream Bridge Interface (`Admissible1D`) -/

structure Admissible1D (f : Nat → Nat) : Prop where
  pin_one     : f 1 = 1
  contained   : ∀ n : Nat, 1 ≤ n → 1 ≤ f n
  strict_drop : ∀ n : Nat, 1 < n → f n < n

/-! ### Section 3 – Projected Canonical Operator (`canonicalReduce`) -/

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
  pin_one := by
    decide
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
      · exact (flat_face_halving n (by omega) ‹_›).2
      · split
        · exact (prop_shell_contraction_div4 n (by omega) ‹_›).2
        · exact (corner_rail_contraction n (by omega) (by omega)).2

/-! ### Section 4 – Well-Founded Collapse -/

def collapse (f : Nat → Nat) (hf : Admissible1D f) (n : Nat) : Nat :=
  if hm1 : n ≤ 1 then
    1
  else
    collapse f hf (f n)
termination_by n
decreasing_by
  exact hf.strict_drop n (by omega)

theorem collapse_eq (f : Nat → Nat) (hf : Admissible1D f) (n : Nat) :
    collapse f hf n = if n ≤ 1 then 1 else collapse f hf (f n) := by
  rw [collapse.eq_1]
  split <;> rfl

theorem enforced_unconditional_closure (f : Nat → Nat) (hf : Admissible1D f)
    (n : Nat) (hn : 1 ≤ n) :
    collapse f hf n = 1 := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [collapse_eq]
    split
    · rfl
    · have hgt1 : 1 < m := by omega
      exact ih (f m) (hf.strict_drop m hgt1) (hf.contained m hn)

theorem canonical_unconditional (n : Nat) (hn : 1 ≤ n) :
    collapse canonicalReduce canonicalReduce_admissible n = 1 :=
  enforced_unconditional_closure canonicalReduce canonicalReduce_admissible n hn

/-! ### Section 5 – Universal Exclusion of Unprojected 1D Drift -/

def classicalUnprojected (n : Nat) : Nat :=
  if n ≤ 1 then 1
  else if n % 2 = 0 then n / 2
  else if (3 * n + 1) % 4 = 0 then (3 * n + 1) / 4
  else (3 * n + 1) / 2

theorem classicalUnprojected_violates_order (n : Nat) (hmod : n % 4 = 3) :
    n < classicalUnprojected n := by
  unfold classicalUnprojected
  split
  · omega
  · split
    · omega
    · split
      · omega
      · omega

theorem classicalUnprojected_not_admissible : ¬ Admissible1D classicalUnprojected := by
  intro hadm
  have hlt : classicalUnprojected 3 < 3 := hadm.strict_drop 3 (by decide)
  have hgt : 3 < classicalUnprojected 3 := classicalUnprojected_violates_order 3 (by decide)
  omega

#print axioms canonical_unconditional
#print axioms classicalUnprojected_not_admissible

end ZeroRegimentEnforced1D
