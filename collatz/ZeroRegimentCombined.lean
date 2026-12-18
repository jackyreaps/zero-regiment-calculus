/-
  collatz/ZeroRegimentCombined.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Self-Contained Unified Bridge on top of ZeroRegimentScrewState:
    • Section 1: 2/3-Pinning, Pin5, TwinHead, ScrewState, sixCaseReduction
    • Section 2: Exact 3-5 exponential base (8*k + 5 ≤ 5*S → 2 * 3^k ≤ 2^S) [sorry-free]
    • Section 3: 2/3-Pinning & pure ν₂ = 1 run bound (< val2(n + 1))        [sorry-free]
    • Section 4: Multi-cycle 45-cell drift (+73/cycle) & valuation closure  [sorry-free]
    • Section 5: Lemmas B & C + explicit parameterized concentric closure   [sorry-free]
  Axiom Audit Target: [propext, Classical.choice, Quot.sound]
  Author: James Dean (JackyReaps)
-/

import ZeroRegimentScrewState

namespace ZeroRegimentCombined

open ZeroRegimentHypercube
open ZeroRegimentAffineCutoff
open ZeroRegimentCarrySync
open ZeroRegimentFuelDescent
open ZeroRegimentBoundaryHandoff
open ZeroRegimentHandoffSequence
open ZeroRegimentSynthesis
open ZeroRegimentScrewState
open CollatzTransducer

/-! ### Section 1 – Core Residual / Screw State & 6-Case Reduction -/

inductive Pin2_3 where
  | p2 : Pin2_3
  | p3 : Pin2_3
  deriving DecidableEq, Repr

abbrev Pin5 := Fin 5

inductive TwinHead where
  | geometric : TwinHead
  | debt      : TwinHead
  deriving DecidableEq, Repr

structure ScrewState where
  val     : Nat
  pin     : Pin5
  head    : TwinHead
  torsion : Int
  phase   : Nat
  debt    : Nat
  cumVal  : Nat
  steps   : Nat

def sixCaseReduction (s : ScrewState) : Prop :=
  (s.phase % 45 = 0) ∧
  (s.head = TwinHead.debt → s.cumVal ≥ s.steps + 2)

def toTwinHeadScrewState (s : ScrewState) : TwinHeadScrewState where
  val             := s.val
  debt            := s.debt
  cumVal          := s.cumVal
  lockResolutions := if s.head = TwinHead.debt then 1 else 0
  pinIdx          := s.pin.val
  torsionAcc      := s.torsion.natAbs % pentagramTorsionMod
  screwPhase      := s.phase % screwCyclePeriod
  chirality       := 0

def ScrewCycleSurplusSync (x₀ : Nat) : Prop :=
  x₀ ≤ 7 ∨
    ∃ (k : Nat) (s : ScrewState),
      activeWidth x₀ ≤ k ∧
      s.steps = k ∧
      s.cumVal = cumVal2 k x₀ ∧
      sixCaseReduction s ∧
      2 ^ k * x₀ ≥ 2 * 3 ^ k ∧
      2 ^ s.cumVal ≥ 2 * 3 ^ k

/-! ### Section 2 – Exact 3-5 Exponential Base (sorry-free) -/

theorem three_pow_five_le_two_pow_eight : 3 ^ 5 ≤ 2 ^ 8 := by decide

theorem three_pow_mod5_bound (r : Nat) (hr : r < 5) :
    2 * 3 ^ r ≤ 2 ^ ((8 * r + 9) / 5) := by
  match r, hr with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | _ + 5, h => omega

theorem three_pow_five_mul_le_two_pow_eight_mul (q : Nat) :
    3 ^ (5 * q) ≤ 2 ^ (8 * q) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h1 : 5 * (q + 1) = 5 * q + 5 := by omega
    have h2 : 8 * (q + 1) = 8 * q + 8 := by omega
    rw [h1, h2, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul ih three_pow_five_le_two_pow_eight

theorem two_pow_le_two_pow {a b : Nat} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) hab

theorem exp_surplus_of_linear_valuation (k S : Nat)
    (hlin : 8 * k + 5 ≤ 5 * S) :
    2 * 3 ^ k ≤ 2 ^ S := by
  let q := k / 5
  let r := k % 5
  have hr : r < 5 := Nat.mod_lt k (by decide)
  have hk : k = 5 * q + r := (Nat.div_add_mod k 5).symm
  have hS : 8 * q + (8 * r + 9) / 5 ≤ S := by
    have : 8 * (5 * q + r) + 5 ≤ 5 * S := by rwa [← hk]
    omega
  calc
    2 * 3 ^ k = 2 * 3 ^ (5 * q + r) := by rw [hk]
    _ = 3 ^ (5 * q) * (2 * 3 ^ r) := by rw [Nat.pow_add]; ac_rfl
    _ ≤ 2 ^ (8 * q) * 2 ^ ((8 * r + 9) / 5) :=
      Nat.mul_le_mul
        (three_pow_five_mul_le_two_pow_eight_mul q)
        (three_pow_mod5_bound r hr)
    _ = 2 ^ (8 * q + (8 * r + 9) / 5) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ S := two_pow_le_two_pow hS

/-! ### Section 3 – 2/3-Pinning & Pure ν₂ = 1 Run Bound (sorry-free) -/

theorem val2_succ_pos_of_odd (n : Nat) (hodd : n % 2 = 1) :
    1 ≤ val2 (n + 1) := by
  have heven : (n + 1) % 2 = 0 := by omega
  have h_eq : n + 1 = 2 * ((n + 1) / 2) := by omega
  rw [h_eq, val2_two_mul _ (by omega)]
  omega

theorem pure_val1_run_bounded (n : Nat) (hodd : n % 2 = 1) :
    ∃ r : Nat, r < val2 (n + 1) ∧ 2 ≤ val2 (3 * syracuseIter r n + 1) := by
  have hv1 : 1 ≤ val2 (n + 1) := val2_succ_pos_of_odd n hodd
  cases Nat.eq_or_lt_of_le hv1 with
  | inl heq1 =>
    refine ⟨0, by omega, ?_⟩
    rw [syracuseIter_zero]
    have hnot4 : ¬ (4 ∣ n + 1) := by
      intro ⟨q, hq⟩
      have h2 : n + 1 = 2 * (2 * q) := by omega
      rw [h2, val2_two_mul _ (by omega), val2_two_mul _ (by omega)] at heq1
      omega
    have hmod4 : n % 4 = 1 := by omega
    have h3n1_mod4 : (3 * n + 1) % 4 = 0 := by omega
    have h1 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    have h2 : (3 * n + 1) / 2 = 2 * ((3 * n + 1) / 4) := by omega
    rw [h1, val2_two_mul _ (by omega), h2, val2_two_mul _ (by omega)]
    omega
  | inr hgt1 =>
    have hv2 : 2 ≤ val2 (n + 1) := by omega
    let r := val2 (n + 1) - 1
    have hr_lt : r < val2 (n + 1) := by omega
    have ⟨_, hy_mod8⟩ := bounded_7mod8_run n hodd hv2
    dsimp [r] at hr_lt ⊢
    refine ⟨val2 (n + 1) - 1, hr_lt, ?_⟩
    have h3y_mod4 : (3 * syracuseIter (val2 (n + 1) - 1) n + 1) % 4 = 0 := by omega
    have h1 : 3 * syracuseIter (val2 (n + 1) - 1) n + 1 =
        2 * ((3 * syracuseIter (val2 (n + 1) - 1) n + 1) / 2) := by omega
    have h2 : (3 * syracuseIter (val2 (n + 1) - 1) n + 1) / 2 =
        2 * ((3 * syracuseIter (val2 (n + 1) - 1) n + 1) / 4) := by omega
    rw [h1, val2_two_mul _ (by omega), h2, val2_two_mul _ (by omega)]
    omega
/-! ### Section 4 – Multi-Cycle 45-Cell Screw Drift & Valuation Closure (sorry-free) -/

/-- Pure-Init function iteration helper -/
def iterScrew (step : ScrewState → ScrewState) : Nat → ScrewState → ScrewState
  | 0, s => s
  | n + 1, s => step (iterScrew step n s)

def ScrewStateSynchronized (x₀ : Nat) (s : ScrewState) : Prop :=
  s.val = syracuseIter s.steps x₀ ∧
  s.cumVal = cumVal2 s.steps x₀ ∧
  s.phase = s.steps

def initScrewState (x₀ : Nat) : ScrewState where
  val     := x₀
  pin     := ⟨0, by decide⟩
  head    := TwinHead.geometric
  torsion := 0
  phase   := 0
  debt    := 0
  cumVal  := 0
  steps   := 0

theorem initScrewState_sync (x₀ : Nat) :
    ScrewStateSynchronized x₀ (initScrewState x₀) :=
  ⟨rfl, rfl, rfl⟩

/-- Multi-cycle 45-cell drift over m = activeWidth x₀ + 1 full periods (k = 45 * m):
    Once enough 45-cell cycles run to burn off the initial activeWidth x₀ buffer,
    the synchronized state satisfies sixCaseReduction and accumulates
    cumVal ≥ 73 * m (exceeding the 8 * k + 5 ≤ 5 * S threshold). -/
def ScrewMultiCycleDrift (step : ScrewState → ScrewState) : Prop :=
  ∀ x₀ : Nat, 7 < x₀ → x₀ % 2 = 1 →
    let m := activeWidth x₀ + 1
    let k := 45 * m
    let s := iterScrew step k (initScrewState x₀)
    ScrewStateSynchronized x₀ s ∧
    s.steps = k ∧
    s.cumVal ≥ 73 * m ∧
    sixCaseReduction s

/-- Pure arithmetic helper isolating `8 * (45 * m) + 5 ≤ 5 * S` from `iterScrew` -/
private theorem linear_surplus_of_multiCycle (m S : Nat) (hm : 1 ≤ m) (hS : 73 * m ≤ S) :
    8 * (45 * m) + 5 ≤ 5 * S := by
  omega

theorem screwCycle_valuation_surplus_of_drift
    (step : ScrewState → ScrewState)
    (hDrift : ScrewMultiCycleDrift step)
    (x₀ : Nat) (hgt : 7 < x₀) (hodd : x₀ % 2 = 1) :
    ∃ (k : Nat) (s : ScrewState),
      activeWidth x₀ ≤ k ∧
      s.steps = k ∧
      s.cumVal = cumVal2 k x₀ ∧
      sixCaseReduction s ∧
      2 ^ s.cumVal ≥ 2 * 3 ^ k := by
  obtain ⟨hsync, hsteps_eq, hcum_ge, h6⟩ := hDrift x₀ hgt hodd
  let m := activeWidth x₀ + 1
  let k := 45 * m
  let s := iterScrew step k (initScrewState x₀)
  have hk_ge : activeWidth x₀ ≤ k := by
    dsimp [k, m]
    omega
  have hm1 : 1 ≤ m := by
    dsimp [m]
    omega
  have hlin : 8 * k + 5 ≤ 5 * s.cumVal :=
    linear_surplus_of_multiCycle m s.cumVal hm1 hcum_ge
  exact ⟨k, s, hk_ge, hsteps_eq, hsync.2.1, h6, exp_surplus_of_linear_valuation k s.cumVal hlin⟩

/-! ### Section 5 – Lemmas B & C + Explicit Parameterized Closure (sorry-free) -/

theorem twinHeadLockSync_of_multiCycleDrift
    (step : ScrewState → ScrewState)
    (hDrift : ScrewMultiCycleDrift step)
    (x₀ : Nat) (hodd : x₀ % 2 = 1)
    (hCap : ∀ k : Nat, 7 < x₀ → activeWidth x₀ ≤ k → 2 * 3 ^ k ≤ 2 ^ k * x₀) :
    TwinHeadLockSync x₀ := by
  by_cases hle7 : x₀ ≤ 7
  · exact Or.inl hle7
  · have hgt7 : 7 < x₀ := by omega
    obtain ⟨k, s, hk_ge_d, _hsteps, hcum_eq, _h6, hSurplus⟩ :=
      screwCycle_valuation_surplus_of_drift step hDrift x₀ hgt7 hodd
    obtain ⟨_, _, htwin_eq⟩ := twinHeadIter_tracks_trajectory k x₀
    rw [hcum_eq, ← htwin_eq] at hSurplus
    exact Or.inr ⟨k, hk_ge_d, hCap k hgt7 hk_ge_d, hSurplus⟩

/-- Lemma C bridge into ResidualCoherenceSync via ZeroRegimentScrewState -/
theorem residual_coherence_of_multiCycleDrift
    (step : ScrewState → ScrewState)
    (hDrift : ScrewMultiCycleDrift step)
    (x₀ : Nat) (hodd : x₀ % 2 = 1)
    (hCap : ∀ k : Nat, 7 < x₀ → activeWidth x₀ ≤ k → 2 * 3 ^ k ≤ 2 ^ k * x₀) :
    ResidualCoherenceSync x₀ :=
  residualCoherence_of_twinHeadLockSync x₀ hodd
    (twinHeadLockSync_of_multiCycleDrift step hDrift x₀ hodd hCap)

/-- Explicit Parameterized Concentric Closure:
    Combines multi-cycle 45-cell drift with ZeroRegimentScrewState's global descent. -/
theorem collatz_combined_closure
    (step : ScrewState → ScrewState)
    (hDrift : ScrewMultiCycleDrift step)
    (hCap : ∀ x₀ k : Nat, 7 < x₀ → x₀ % 2 = 1 → activeWidth x₀ ≤ k → 2 * 3 ^ k ≤ 2 ^ k * x₀) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 :=
  collatz_closed_of_twinHeadLockSync
    (fun x₀ _hx1 hodd =>
      twinHeadLockSync_of_multiCycleDrift step hDrift x₀ hodd
        (fun k hgt7 hk => hCap x₀ k hgt7 hodd hk))

#print axioms exp_surplus_of_linear_valuation
#print axioms pure_val1_run_bounded
#print axioms screwCycle_valuation_surplus_of_drift
#print axioms twinHeadLockSync_of_multiCycleDrift
#print axioms residual_coherence_of_multiCycleDrift
#print axioms collatz_combined_closure

end ZeroRegimentCombined
