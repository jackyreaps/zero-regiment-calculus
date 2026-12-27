/-
  ZRCClosure.lean — Top-Level Dual-Closure Entry Point
  Zero-Regiment Calculus (ZRC) — Collatz Sector
  Lean 4 (v4.14.0), Init-only
  Author: James Dean (JackyReaps)

  Run:
    LEAN_PATH="$(pwd)/foundation:$(pwd)/collatz" lean ZRCClosure.lean

  A — Impossibility of unprojected 1D Peano target
  B — Unconditional closure of restored / confined carriers
     • canonicalReduce_reaches_one (alias canonical_unconditional)
     • canonicalFixedShell_unconditional
     • streakFuel_burns_* on FiberState
-/

import KernelRepresentationObstruction
import ZeroRegimentFoundation
import PeanoRefutation
import ZeroRegimentCollatzObstruction
import ZeroRegimentEnforced1D
import ZeroRegimentShellLine
import CollatzStatement
import ZeroRegimentLift

namespace ZRCClosure

open FoundationObstruction
open ZeroRegimentFoundation
open ZeroRegimentCollatzObstruction
open ZeroRegimentEnforced1D
open ZeroRegimentShellLine
open CollatzStatement
open ZeroRegimentLift

/-! A — Impossibility -/

#check @peano_origin_obstruction
#print axioms peano_origin_obstruction

#check @no_surjective_peano_representation
#print axioms no_surjective_peano_representation

#check @nat_cannot_faithfully_lift_oriented_math
#print axioms nat_cannot_faithfully_lift_oriented_math

#check @collatz_peano_kernel_obstruction
#print axioms collatz_peano_kernel_obstruction

#check @reflect_involutive
#print axioms reflect_involutive

#check @canonicalBridgeSeed_closed
#print axioms canonicalBridgeSeed_closed

#check @peano_projection_not_injective
#print axioms peano_projection_not_injective

#check @peano_collapses_cubic_duality
#print axioms peano_collapses_cubic_duality

#check @peano_witness_erasure_disproof
#print axioms peano_witness_erasure_disproof

#check @classicalUnprojected_not_admissible
#print axioms classicalUnprojected_not_admissible

/-! B — Restored / confined carriers -/

#check @canonicalReduce_admissible
#print axioms canonicalReduce_admissible

#check @canonicalReduce_reaches_one
#print axioms canonicalReduce_reaches_one

#check @canonical_unconditional
#print axioms canonical_unconditional

#check @embedTight
#check @fixedShell_reaches_one
#print axioms fixedShell_reaches_one

#check @canonicalFixedShell_unconditional
#print axioms canonicalFixedShell_unconditional

/-! Fiber fuel + pure-Nat streak (no shell_confinement) -/

#check @three_mod4_streak_exits_to_one_mod4
#print axioms three_mod4_streak_exits_to_one_mod4

#check @streakFuel_burns_on_three_mod4
#print axioms streakFuel_burns_on_three_mod4

#check @streakFuel_burns_to_one_mod4
#print axioms streakFuel_burns_to_one_mod4

end ZRCClosure