/-
  foundation/PeanoRefutation.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Demonstrates that any symmetry-respecting scalar projection `ZRSpace → Nat`
  is non-injective, and that no Nat-level predicate can separate reflection-paired states.
  Axiom Audit Target: [] / [propext, Quot.sound]
  Author: James Dean (JackyReaps)
-/

import ZeroRegimentFoundation

namespace ZeroRegimentFoundation

/-- Init-only injectivity (no Mathlib `Function.Injective`). -/
def Injective {α β : Sort _} (f : α → β) : Prop :=
  ∀ ⦃a₁ a₂⦄, f a₁ = f a₂ → a₁ = a₂

/-- Any scalar projection from `ZRSpace` into Peano `Nat` -/
structure PeanoProjection where
  proj : ZRSpace → Nat

/-- Distinct chiral states in `ZRSpace` -/
def stateLeft : ZRSpace :=
  .couple .p0 .t0 .left .unit

def stateRight : ZRSpace :=
  .couple .p0 .t0 .right .unit

/-- Distinct antipodal cubic-cell states -/
def cellPrimary : ZRSpace :=
  .cell .fXPos .c000 .hinge45 .unit

def cellDual : ZRSpace :=
  .cell .fXNeg .c111 .hinge45 .unit

theorem stateLeft_ne_stateRight : stateLeft ≠ stateRight := by
  decide

theorem cellPrimary_ne_cellDual : cellPrimary ≠ cellDual := by
  decide

/-- Reflection swaps the chiral pair. -/
theorem reflect_stateLeft : reflect stateLeft = stateRight := rfl

/-- Reflection swaps the antipodal cubic-cell pair. -/
theorem reflect_cellPrimary : reflect cellPrimary = cellDual := rfl

/-- Any reflection-invariant projection into `Nat` is non-injective. -/
theorem peano_projection_not_injective (P : PeanoProjection)
    (hsym : ∀ x, P.proj (reflect x) = P.proj x) :
    ¬ Injective P.proj := by
  intro hinj
  have h_eq : P.proj stateLeft = P.proj stateRight := by
    rw [← reflect_stateLeft, hsym stateLeft]
  exact stateLeft_ne_stateRight (hinj h_eq)

/-- Any reflection-invariant projection collapses antipodal cubic-cell duals. -/
theorem peano_collapses_cubic_duality (P : PeanoProjection)
    (hsym : ∀ x, P.proj (reflect x) = P.proj x) :
    P.proj cellPrimary = P.proj cellDual := by
  rw [← reflect_cellPrimary, hsym cellPrimary]

/-- Theorem 5: No `Nat`-level predicate can separate chiral states after reflection-invariant projection. -/
theorem peano_erases_chiral_witness (P : PeanoProjection)
    (hsym : ∀ x, P.proj (reflect x) = P.proj x)
    (W : Nat → Prop) :
    W (P.proj stateLeft) ↔ W (P.proj stateRight) := by
  have h_eq : P.proj stateLeft = P.proj stateRight := by
    rw [← reflect_stateLeft, hsym stateLeft]
  rw [h_eq]

/-- Theorem 6: No `Nat`-level witness or potential function can separate antipodal cubic cells. -/
theorem peano_erases_cubic_witness (P : PeanoProjection)
    (hsym : ∀ x, P.proj (reflect x) = P.proj x)
    (W : Nat → Prop) :
    W (P.proj cellPrimary) ↔ W (P.proj cellDual) := by
  rw [peano_collapses_cubic_duality P hsym]

/-- Theorem 7: Combined witness-erasure impossibility across chiral and cubic-cell states. -/
theorem peano_witness_erasure_disproof (P : PeanoProjection)
    (hsym : ∀ x, P.proj (reflect x) = P.proj x)
    (W : Nat → Prop) :
    (W (P.proj stateLeft) ↔ W (P.proj stateRight)) ∧
    (W (P.proj cellPrimary) ↔ W (P.proj cellDual)) :=
  ⟨peano_erases_chiral_witness P hsym W, peano_erases_cubic_witness P hsym W⟩

#print axioms stateLeft_ne_stateRight
#print axioms cellPrimary_ne_cellDual
#print axioms peano_projection_not_injective
#print axioms peano_collapses_cubic_duality
#print axioms peano_erases_chiral_witness
#print axioms peano_erases_cubic_witness
#print axioms peano_witness_erasure_disproof

end ZeroRegimentFoundation