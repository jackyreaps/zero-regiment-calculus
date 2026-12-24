/-
  ZRCClosure.lean — Top-Level Verification Entry (honest audit)
  Zero-Regiment Calculus (ZRC) — Collatz sector
  Lean 4 (v4.14.0), Init-only

  This file is the primary verifier-facing entry point. It only #checks theorems
  that currently compile with zero sorryAx in this repository state.

  Primary ZRC claim (architecture):
    • Unprojected 1D Peano folding is not the independent problem target.
    • Reflective ZRSpace closes; scalar projections erase chiral witnesses.
    • Optional classical adapters (CollatzStatement / ZeroRegimentLift) live under collatz/.

  Author: James Dean (JackyReaps)
-/

import ZeroRegimentFoundation
import PeanoRefutation
import CollatzStatement
-- import ZeroRegimentEnforced1D   -- NOT YET GREEN (see note below)
-- import ZeroRegimentZRSpaceBridge -- depends on intermediate modules; deferred

namespace ZRCClosure

/-! ### 1. Upstream non-Peano geometric closure (0 axioms) -/

#check @ZeroRegimentFoundation.reflect_involutive
#check @ZeroRegimentFoundation.canonicalBridgeSeed_closed
#print axioms ZeroRegimentFoundation.reflect_involutive
#print axioms ZeroRegimentFoundation.canonicalBridgeSeed_closed

/-! ### 2. Disproof of lossy scalar Nat folding (0 axioms)

  peano_projection_not_injective / peano_collapses_cubic_duality / witness erasure
  live in foundation/PeanoRefutation.lean under namespace ZeroRegimentFoundation.
-/

#check @ZeroRegimentFoundation.peano_projection_not_injective
#check @ZeroRegimentFoundation.peano_collapses_cubic_duality
#check @ZeroRegimentFoundation.peano_erases_chiral_witness
#check @ZeroRegimentFoundation.peano_erases_cubic_witness
#check @ZeroRegimentFoundation.peano_witness_erasure_disproof
#print axioms ZeroRegimentFoundation.peano_projection_not_injective
#print axioms ZeroRegimentFoundation.peano_witness_erasure_disproof

/-! ### 3. Deterministic 3 [MOD 4] streak exit (Init; [propext, Quot.sound])

  Pure-Nat streak rail fact used by bridges. Not a full classical Collatz claim.
-/

#check @CollatzStatement.three_mod4_streak_exits_to_one_mod4
#print axioms CollatzStatement.three_mod4_streak_exits_to_one_mod4

/-! ### Status notes (do not delete — keeps reviewers honest)

  GREEN now:
    • foundation/ZeroRegimentFoundation.lean — reflect_involutive, canonicalBridgeSeed_closed
    • foundation/PeanoRefutation.lean — non-injectivity + witness erasure
    • collatz/CollatzStatement.lean — three_mod4_streak_exits_to_one_mod4
    • collatz/ZeroRegimentLift.lean — conjugacy, fuel burn, transport adapters
      (standardCollatz_of_lifted_termination / standardCollatz_of_shell_confinement
       remain parametric on h_zr_term or hConfined+hNoCycle by design)

  NOT GREEN yet (do not advertise as unconditional in README until fixed):
    • collatz/ZeroRegimentEnforced1D.lean
        – collapse / Nat.strongRecOn_eq issues
        – classicalUnprojected_violates_order omega gap
        – #print axioms currently reports sorryAx
    • collatz/ZeroRegimentZRSpaceBridge.lean
        – syracuseProjected1D_unconditional not re-audited in this pass
        – depends on Combined / Hypercube / transducer chain

  Architectural stance (for external refutation attempts):
    Treating unprojected StandardCollatzStatement as the sole target ignores
    peano_projection_not_injective. Inside ZRC the primary closed objects are
    reflective ZRSpace and admissible projected 1D operators once those modules
    are green. Classical adapters are optional translation layers, not the
    foundation claim.
-/

end ZRCClosure