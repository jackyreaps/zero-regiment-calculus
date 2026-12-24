/-
  ZRCClosure.lean — Top-Level Unconditional / Dual-Closure Entry Point
  Zero-Regiment Calculus (ZRC) — Collatz Sector
  Toolchain: Pure Lean 4 (v4.14.0), Init-only (zero Mathlib, zero external deps)
  Author: James Dean (JackyReaps)

  PURPOSE
  -------
  Single verifier-facing file. Running

    LEAN_PATH="$(pwd):$(pwd)/foundation:$(pwd)/collatz" lean ZRCClosure.lean

  prints every green signature and its #print axioms audit.

  GREEN: foundation, PeanoRefutation, Enforced1D, ZRSpaceBridge,
         CollatzStatement streak, ZeroRegimentLift conjugacy/fuel/adapters
-/

import ZeroRegimentFoundation
import PeanoRefutation
import CollatzStatement
import ZeroRegimentLift
import ZeroRegimentEnforced1D
import ZeroRegimentZRSpaceBridge

namespace ZRCClosure

open ZeroRegimentFoundation
open CollatzStatement
open ZeroRegimentLift
open ZeroRegimentEnforced1D
open ZeroRegimentZRSpaceBridge

/-! LAYER 1 — Upstream non-Peano geometric closure -/

#check @reflect_involutive
#print axioms reflect_involutive

#check @canonicalBridgeSeed_closed
#print axioms canonicalBridgeSeed_closed

/-! LAYER 2 — Disproof of lossy scalar Nat folding -/

#check @peano_projection_not_injective
#print axioms peano_projection_not_injective

#check @peano_collapses_cubic_duality
#print axioms peano_collapses_cubic_duality

#check @peano_erases_chiral_witness
#print axioms peano_erases_chiral_witness

#check @peano_erases_cubic_witness
#print axioms peano_erases_cubic_witness

#check @peano_witness_erasure_disproof
#print axioms peano_witness_erasure_disproof

/-! LAYER 2b — Enforced 1D projected kernel & ZRSpace orientation bridge -/

#check @canonicalReduce_admissible
#print axioms canonicalReduce_admissible

#check @canonical_unconditional
#print axioms canonical_unconditional

#check @classicalUnprojected_not_admissible
#print axioms classicalUnprojected_not_admissible

#check @syracuseProjected1D_unconditional
#print axioms syracuseProjected1D_unconditional

#check @ascending_rail_exact_gap
#check @syracuseProjected1D_5mod8_width_drop

/-! LAYER 3 — Pure-Nat streak rail -/

#check @three_mod4_streak_exits_to_one_mod4
#print axioms three_mod4_streak_exits_to_one_mod4

/-! LAYER 4 — Semi-conjugacy lift & shell adapter -/

#check @val2_of_odd
#check @val2_two_mul
#check @val2_three_mul
#print axioms val2_three_mul

#check @proj_ZRStep_commutes
#check @proj_iterate_commutes
#print axioms proj_iterate_commutes

#check @streakFuel_burns_on_three_mod4
#check @streakFuel_burns_to_one_mod4
#print axioms streakFuel_burns_to_one_mod4

#check @syracuse_eq_proj_ZRStep_block
#print axioms syracuse_eq_proj_ZRStep_block

#check @standardCollatz_of_lifted_termination
#print axioms standardCollatz_of_lifted_termination

#check @pigeonhole_bounded
#check @hits_one_of_repeat
#check @standardCollatz_of_shell_confinement
#print axioms standardCollatz_of_shell_confinement

end ZRCClosure
