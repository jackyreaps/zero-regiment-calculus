/-
  foundation/PeanoRefutation.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Demonstrates that any symmetry-respecting scalar projection `ZRSpace → Nat`
  is non-injective (collapses distinct chiral and cubic-cell states onto identical `Nat` values).
  Axiom Audit Target: [propext, Quot.sound]
  Author: James Dean (JackyReaps)
-/

import ZeroRegimentFoundation

namespace ZeroRegimentFoundation

/-- Any scalar projection from `ZRSpace` into Peano `Nat` -/
structure PeanoProjection where
  proj : ZRSpace → Nat

/-- Distinct chiral states in `ZRSpace` -/
def stateLeft : ZRSpace :=
  .couple .p0 .t0 .left .unit

def stateRight : ZRSpace :=
  .couple .p0 .t0 .right .unit

/-- Distinct antipodal cubic-cell states in `ZRSpace` -/
def cellPrimary : ZRSpace :=
  .cell .fXPos .c000 .hinge45 .unit

def cellDual : ZRSpace :=
  .cell .fXNeg .c111 .hinge45 .unit

/-- Theorem 1: Opposite chiral states are strictly distinct in `ZRSpace` -/
theorem stateLeft_ne_stateRight : stateLeft ≠ stateRight := by
  decide

/-- Theorem 2: Antipodal cubic-cell states are strictly distinct in `ZRSpace` -/
theorem cellPrimary_ne_cellDual : cellPrimary ≠ cellDual := by
  decide

/-- Theorem 3: Any reflection-invariant projection into `Nat` is non-injective (lossy).
    (Statement avoids `Function.Injective` — the injectivity predicate is inlined.) -/
theorem peano_projection_not_injective (P : PeanoProjection)
    (hsym : ∀ x, P.proj (reflect x) = P.proj x) :
    ¬ (∀ a b, P.proj a = P.proj b → a = b) := by
  intro hinj
  have h_eq : P.proj stateLeft = P.proj stateRight := by
    have href : reflect stateLeft = stateRight := rfl
    rw [← href, hsym stateLeft]
  exact stateLeft_ne_stateRight (hinj stateLeft stateRight h_eq)

/-- Theorem 4: Any reflection-invariant projection collapses antipodal 6-face / 8-corner cells -/
theorem peano_collapses_cubic_duality (P : PeanoProjection)
    (hsym : ∀ x, P.proj (reflect x) = P.proj x) :
    P.proj cellPrimary = P.proj cellDual := by
  have href : reflect cellPrimary = cellDual := rfl
  rw [← href, hsym cellPrimary]

#print axioms stateLeft_ne_stateRight
#print axioms cellPrimary_ne_cellDual
#print axioms peano_projection_not_injective
#print axioms peano_collapses_cubic_duality

end ZeroRegimentFoundation