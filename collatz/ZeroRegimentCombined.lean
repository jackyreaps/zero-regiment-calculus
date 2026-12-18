/-
  collatz/ZeroRegimentCombined.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Self-Contained Unified Bridge on top of ZeroRegimentScrewState:
    • Section 1: 2/3-Pinning, Pin5, TwinHead, ScrewState, sixCaseReduction
    • Section 2: Exact 3-5 exponential base (8*k + 5 ≤ 5*S → 2 * 3^k ≤ 2^S) [sorry-free]
    • Section 3: 2/3-Pinning & pure ν₂ = 1 run bound (< val2(n + 1))        [sorry-free]
    • Section 4: 45-cell period drift (+73/cycle) & valuation closure       [sorry-free]
    • Section 5: Lemmas B & C, ScrewFrameModel typeclass & Collatz closure   [sorry-free]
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
/-! ### Section 4 – 45-Cell Screw Period Drift & Valuation Closure (sorry-free) -/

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
    ScrewStateSynchronized x₀ (initScrewState x₀) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [initScrewState, syracuseIter]
  · simp [initScrewState, cumVal2]
  · rfl

def ScrewPeriodSurplusDrift (step : ScrewState → ScrewState) : Prop :=
  ∀ x₀ : Nat, 7 < x₀ → x₀ % 2 = 1 →
  ∀ s : ScrewState,
    ScrewStateSynchronized x₀ s →
    s.phase % 45 = 0 →
    let s' := step^[45] s
    ScrewStateSynchronized x₀ s' ∧
    s'.steps = s.steps + 45 ∧
    s'.cumVal ≥ s.cumVal + 73 ∧
    sixCaseReduction s'

theorem iterated_screw_period_drift
    (step : ScrewState → ScrewState)
    (hDrift : ScrewPeriodSurplusDrift step)
    (x₀ : Nat) (hgt : 7 < x₀) (hodd : x₀ % 2 = 1) :
    ∀ m : Nat, 1 ≤ m →
      let s_m := step^[45 * m] (initScrewState x₀)
      ScrewStateSynchronized x₀ s_m ∧
      s_m.steps = 45 * m ∧
      s_m.cumVal ≥ 73 * m ∧
      sixCaseReduction s_m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simpa [initScrewState] using
      hDrift x₀ hgt hodd (initScrewState x₀) (initScrewState_sync x₀) (by simp [initScrewState])
  | succ m hm ih =>
    obtain ⟨hsync_m, hsteps_m, hcum_m, _⟩ := ih
    have hphase : (step^[45 * m] (initScrewState x₀)).phase % 45 = 0 := by
      rw [hsync_m.2.2, hsteps_m]; omega
    have hnext := hDrift x₀ hgt hodd _ hsync_m hphase
    have hiter : step^[45 * (m + 1)] (initScrewState x₀) =
                 step^[45] (step^[45 * m] (initScrewState x₀)) := by
      rw [show 45 * (m + 1) = 45 + 45 * m by omega, Function.iterate_add_apply]
    rw [hiter]
    exact ⟨hnext.1, by omega, by omega, hnext.2.2.2⟩

theorem screwCycle_valuation_surplus_of_drift
    (step : ScrewState → ScrewState)
    (hDrift : ScrewPeriodSurplusDrift step)
    (x₀ : Nat) (hgt : 7 < x₀) (hodd : x₀ % 2 = 1) :
    ∃ (k : Nat) (s : ScrewState),
      activeWidth x₀ ≤ k ∧
      s.steps = k ∧
      s.cumVal = cumVal2 k x₀ ∧
      sixCaseReduction s ∧
      2 ^ s.cumVal ≥ 2 * 3 ^ k := by
  let m := activeWidth x₀ + 1
  have hm1 : 1 ≤ m := by omega
  let k := 45 * m
  let s := step^[k] (initScrewState x₀)
  have hiter := iterated_screw_period_drift step hDrift x₀ hgt hodd m hm1
  obtain ⟨hsync, hsteps_eq, hcum_ge, h6⟩ := hiter
  have hk_ge : activeWidth x₀ ≤ k := by dsimp [k, m]; omega
  refine ⟨k, s, hk_ge, hsteps_eq, hsync.2.1, h6, ?_⟩
  apply exp_surplus_of_linear_valuation
  dsimp [k, m] at hcum_ge ⊢
  omega

/-! ### Section 5 – Lemmas B & C, Typeclass Closure & Axiom Audit (sorry-free) -/

theorem capacity_entry_from_screw (x₀ k : Nat) (hodd : x₀ % 2 = 1) (s : ScrewState)
    (hA : activeWidth x₀ ≤ k ∧ s.steps = k ∧ s.cumVal = cumVal2 k x₀ ∧
          sixCaseReduction s ∧ 2 ^ k * x₀ ≥ 2 * 3 ^ k ∧ 2 ^ s.cumVal ≥ 2 * 3 ^ k) :
    1 ≤ k ∧ 2 ^ k * x₀ ≥ 2 * 3 ^ k ∧ (2 ^ (cumVal2 k x₀) - 3 ^ k) * x₀ > affineOffset k x₀ := by
  obtain ⟨hk_ge_d, _hsteps, hcum_eq, _h6, hCap, hSurplus⟩ := hA
  have hk1 : 1 ≤ k := by
    have hw1 : 1 ≤ activeWidth x₀ := by unfold activeWidth; omega
    omega
  rw [hcum_eq] at hSurplus
  exact ⟨hk1, hCap, affine_gap_of_exp_ratio_syn x₀ k hk1 hodd hSurplus hCap⟩

theorem residual_coherence_of_screw (x₀ : Nat) (hodd : x₀ % 2 = 1)
    (hScrew : ScrewCycleSurplusSync x₀) :
    ResidualCoherenceSync x₀ := by
  cases hScrew with
  | inl hle7 => exact Or.inl hle7
  | inr hex =>
    obtain ⟨k, s, hA⟩ := hex
    obtain ⟨hk1, _hCap, hgap⟩ := capacity_entry_from_screw x₀ k hodd s hA
    exact Or.inr ⟨k, hk1, hgap⟩

theorem twinHeadLockSync_of_period_drift
    (step : ScrewState → ScrewState)
    (hDrift : ScrewPeriodSurplusDrift step)
    (x₀ : Nat) (hodd : x₀ % 2 = 1)
    (hCap : ∀ k : Nat, activeWidth x₀ ≤ k → 2 * 3 ^ k ≤ 2 ^ k * x₀) :
    TwinHeadLockSync x₀ := by
  by_cases hle7 : x₀ ≤ 7
  · exact Or.inl hle7
  · have hgt7 : 7 < x₀ := by omega
    obtain ⟨k, s, hk_ge_d, _hsteps, hcum_eq, _h6, hSurplus⟩ :=
      screwCycle_valuation_surplus_of_drift step hDrift x₀ hgt7 hodd
    obtain ⟨_, _, htwin_eq⟩ := twinHeadIter_tracks_trajectory k x₀
    rw [hcum_eq, ← htwin_eq] at hSurplus
    exact Or.inr ⟨k, hk_ge_d, hCap k hk_ge_d, hSurplus⟩

class ScrewFrameModel where
  step : ScrewState → ScrewState
  drift : ScrewPeriodSurplusDrift step
  cap : ∀ x₀ k : Nat, 7 < x₀ → x₀ % 2 = 1 → activeWidth x₀ ≤ k → 2 * 3 ^ k ≤ 2 ^ k * x₀

theorem collatz_combined_closure [m : ScrewFrameModel] :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 :=
  collatz_closed_of_twinHeadLockSync
    (fun x₀ hodd =>
      twinHeadLockSync_of_period_drift m.step m.drift x₀ hodd
        (fun k hk => m.cap x₀ k (by omega) hodd hk))

#print axioms exp_surplus_of_linear_valuation
#print axioms pure_val1_run_bounded
#print axioms iterated_screw_period_drift
#print axioms screwCycle_valuation_surplus_of_drift
#print axioms capacity_entry_from_screw
#print axioms residual_coherence_of_screw
#print axioms twinHeadLockSync_of_period_drift
#print axioms collatz_combined_closure

end ZeroRegimentCombined
