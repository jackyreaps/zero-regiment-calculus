/-
  collatz/ZeroRegimentCollatzObstruction.lean
  Collatz multi-axis instantiation of the Peano carrier obstruction
  Lean 4 (v4.14.0), Init-only
  Author: James Dean (JackyReaps)
-/

import KernelRepresentationObstruction
import ZeroRegimentFoundation
import PeanoRefutation
import ZeroRegimentEnforced1D

namespace ZeroRegimentCollatzObstruction

open FoundationObstruction
open ZeroRegimentFoundation
open ZeroRegimentEnforced1D

structure CollatzAxisState where
  shift     : Int
  chirality : Bool

def axisStep (s : CollatzAxisState) : CollatzAxisState :=
  { s with shift := s.shift + 1 }

def axisPred (s : CollatzAxisState) : CollatzAxisState :=
  { s with shift := s.shift - 1 }

def axisInv (s : CollatzAxisState) : CollatzAxisState :=
  { s with chirality := !s.chirality }

def collatzEnclosedSpace : EnclosedRelationalSpace CollatzAxisState where
  step := axisStep
  pred_exists := fun s => ⟨axisPred s, by
    cases s with
    | mk sh ch =>
      simp only [axisStep, axisPred]
      congr 1
      omega⟩
  inv := axisInv
  inv_invol := fun s => by
    cases s with
    | mk sh ch =>
      simp only [axisInv]
      cases ch <;> rfl
  witness := ⟨0, true⟩
  witness_nontriv := by
    intro h
    injection h with _ hch
    contradiction

theorem collatz_peano_kernel_obstruction
    (proj : CollatzAxisState → Nat)
    (h_step : ∀ s : CollatzAxisState, proj (axisStep s) = Nat.succ (proj s))
    (h_inv  : ∀ s : CollatzAxisState, proj (axisInv s) = proj s) :
    (∀ s : CollatzAxisState, proj s ≠ 0) ∧
    (¬ ∀ n : Nat, ∃ s : CollatzAxisState, proj s = n) ∧
    (¬ ∀ s₁ s₂ : CollatzAxisState, proj s₁ = proj s₂ → s₁ = s₂) ∧
    (¬ ∃ lift : Nat → CollatzAxisState, ∀ s : CollatzAxisState, lift (proj s) = s) :=
  ⟨peano_origin_obstruction collatzEnclosedSpace natSuccessorCarrier proj h_step,
   no_surjective_peano_representation collatzEnclosedSpace proj h_step,
   (no_faithful_orientation_embedding collatzEnclosedSpace proj h_inv).1,
   (no_faithful_orientation_embedding collatzEnclosedSpace proj h_inv).2⟩

#print axioms collatzEnclosedSpace
#print axioms collatz_peano_kernel_obstruction

end ZeroRegimentCollatzObstruction