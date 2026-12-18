/-
  collatz/ZeroRegimentScrewState.lean
  Zero-Dependency Lean 4 (v4.14.0)
  7-to-8 -> 9 Constraint-Lock Resolution & Orthogonal Twin-Head Transport:
  - Human Medium 9-Constraint Scale (5-6 Partial, 7-8 Near-Complete / Degraded Triad, 9 Complete 7/7 Lock)
  - Resileos Orthogonal Twin-Head Pair (Geometric Manifold Head + Variational/FEP Reduction Head)
  - Native ZRC 5-Pin Screw Orientation & 3-5 Pentagram Torsion
  - Lemmas A, B, and C bridging TwinHeadLockSync -> ResidualCoherenceSync -> Collatz Closure.
  Axiom Audit Target: [propext, Classical.choice, Quot.sound]
  Author: James Dean (JackyReaps)
-/
import ZeroRegimentSynthesis

namespace ZeroRegimentScrewState

open ZeroRegimentHypercube
open ZeroRegimentAffineCutoff
open ZeroRegimentCarrySync
open ZeroRegimentFuelDescent
open ZeroRegimentBoundaryHandoff
open ZeroRegimentHandoffSequence
open ZeroRegimentSynthesis
open CollatzTransducer

/-! ### Section 1: 9-Constraint Unit Scale (7-8 Degraded Triad -> 9 Complete 7/7 Lock) -/

/-- The 9-Constraint Unit ceiling (7/7 engine lock at scale 9) -/
def nineConstraintLockScale : Nat := 9

/-- 5-pin orientation frame on the residual waist -/
def numOrientationPins : Nat := 5

/-- Elementary 3-5 pentagram belt torsion modulus (3 * 5 = 15) -/
def pentagramTorsionMod : Nat := 3 * numOrientationPins

/-- Native 45-cell screw period combining the 9-Constraint Unit and 5-Pin frame (9 * 5 = 45) -/
def screwCyclePeriod : Nat := nineConstraintLockScale * numOrientationPins

/-- Constraint scale regime of an odd state x on the 9-Constraint Unit:
    - 8 : Near-complete 7-8 window (full triad with one degraded constraint: x ≡ 7 or 3 mod 8)
    - 9 : Complete 7/7 lock resolution (contractive pin firing: x ≡ 5 mod 8, ν₂(3x+1) ≥ 3)
    - 6 : Partial two-brain coupling reset (x ≡ 1 mod 8, ν₂(3x+1) = 2) -/
def constraintScaleRegime (x : Nat) : Nat :=
  if x % 8 = 5 then 9
  else if x % 8 = 1 then 6
  else 8

/-- Exact equivalence between 7/7 lock resolution (scale = 9) and contractive pin firing (ν₂(3x+1) ≥ 3) -/
theorem lockScaleNine_iff_val2_ge_three (x : Nat) (hodd : x % 2 = 1) :
    constraintScaleRegime x = 9 ↔ 3 ≤ val2 (3 * x + 1) := by
  unfold constraintScaleRegime
  constructor
  · intro h9
    by_cases h5 : x % 8 = 5
    · have heq : 3 * x + 1 = 8 * ((3 * x + 1) / 8) := by omega
      have hpos : 1 ≤ (3 * x + 1) / 8 := by omega
      rw [heq, val2_eight_mul _ hpos]
      omega
    · by_cases h1 : x % 8 = 1
      · simp [h5, h1] at h9
      · simp [h5, h1] at h9
  · intro hv3
    by_cases h5 : x % 8 = 5
    · simp [h5]
    · by_cases h1 : x % 8 = 1
      · have hv2 : val2 (3 * x + 1) = 2 := by
          have heq : 3 * x + 1 = 4 * ((3 * x + 1) / 4) := by omega
          have hq_odd : ((3 * x + 1) / 4) % 2 = 1 := by omega
          rw [heq, val2_four_mul _ (by omega), val2_of_odd _ hq_odd]
        omega
      · have hv1 : val2 (3 * x + 1) = 1 := by
          have hmod4 : (3 * x + 1) % 4 = 2 := by omega
          exact val2_eq_one_of_mod4_two' _ hmod4
        omega

/-! ### Section 2: Orthogonal Twin-Head State Tuple (Geometric Manifold + Variational FEP) -/

/-- Orthogonal Twin-Head residual state pairing:
    - Geometric Manifold Head (pinIdx, torsionAcc, screwPhase, chirality)
    - Variational / FEP Reduction Head (debt, cumVal, lockResolutions) -/
structure TwinHeadScrewState where
  val             : Nat
  debt            : Nat
  cumVal          : Nat
  lockResolutions : Nat
  pinIdx          : Nat
  torsionAcc      : Nat
  screwPhase      : Nat
  chirality       : Nat

/-- Initial Twin-Head screw state for an odd integer x₀ ≥ 1 -/
def initTwinHeadState (x₀ : Nat) : TwinHeadScrewState where
  val             := x₀
  debt            := 0
  cumVal          := 0
  lockResolutions := 0
  pinIdx          := x₀ % numOrientationPins
  torsionAcc      := 0
  screwPhase      := 0
  chirality       := (x₀ / 2) % 2

/-- Single-step coupled transition advancing both orthogonal heads simultaneously -/
def twinHeadStep (st : TwinHeadScrewState) : TwinHeadScrewState :=
  let δ := stepResidualDefect st.val
  let v := val2 (3 * st.val + 1)
  let x' := syracuse st.val
  let isLock9 := if constraintScaleRegime st.val = 9 then 1 else 0
  let κ := (if constraintScaleRegime st.val = 8 then 1 else 2) + δ
  let τ := (3 * κ + 5 * δ) % pentagramTorsionMod
  let pinStep := κ % numOrientationPins
  let pinAdvance := if st.chirality = 0 then pinStep else (numOrientationPins - pinStep)
  { val             := x'
    debt            := st.debt + δ
    cumVal          := st.cumVal + v
    lockResolutions := st.lockResolutions + isLock9
    pinIdx          := (st.pinIdx + pinAdvance) % numOrientationPins
    torsionAcc      := (st.torsionAcc + τ) % pentagramTorsionMod
    screwPhase      := (st.screwPhase + δ) % screwCyclePeriod
    chirality       := st.chirality }

/-- k-step iterated Twin-Head trajectory -/
def twinHeadIter : Nat → TwinHeadScrewState → TwinHeadScrewState
  | 0, st => st
  | k + 1, st => twinHeadIter k (twinHeadStep st)

/-! ### Section 3: Exact Twin-Head Synchronization & Valuation Invariants -/

/-- Every 7-8 -> 9 lock resolution step injects at least 3 units of uncapped 2-adic valuation -/
theorem twinHeadStep_lock9_val2_gain (st : TwinHeadScrewState)
    (hodd : st.val % 2 = 1) (hlock : constraintScaleRegime st.val = 9) :
    (twinHeadStep st).lockResolutions = st.lockResolutions + 1 ∧
    st.cumVal + 3 ≤ (twinHeadStep st).cumVal := by
  have hv3 : 3 ≤ val2 (3 * st.val + 1) :=
    (lockScaleNine_iff_val2_ge_three st.val hodd).mp hlock
  constructor
  · unfold twinHeadStep
    dsimp only
    simp [hlock]
  · unfold twinHeadStep
    dsimp only
    omega

/-- Every odd step advances the coupled 45-cell screw phase non-stationarily -/
theorem twinHeadStep_screwPhase_nonstationary (st : TwinHeadScrewState)
    (hodd : st.val % 2 = 1) (hph : st.screwPhase < screwCyclePeriod) :
    (twinHeadStep st).screwPhase ≠ st.screwPhase := by
  have ⟨hd1, hd2⟩ := stepResidualDefect_bound st.val hodd
  unfold twinHeadStep screwCyclePeriod nineConstraintLockScale numOrientationPins at *
  dsimp only
  omega

private theorem twinHeadIter_tracks_aux (m : Nat) (s : TwinHeadScrewState) :
    (twinHeadIter m s).val = syracuseIter m s.val ∧
    (twinHeadIter m s).debt = s.debt + cumResidualDefect m s.val ∧
    (twinHeadIter m s).cumVal = s.cumVal + cumVal2 m s.val := by
  induction m generalizing s with
  | zero =>
    simp [twinHeadIter, syracuseIter_zero, cumResidualDefect, cumVal2]
  | succ m ih =>
    simp only [twinHeadIter]
    have h_ih := ih (twinHeadStep s)
    have hShift : syracuseIter (m + 1) s.val = syracuseIter m (syracuse s.val) :=
      repeat_succ_apply syrNext m s.val
    simp only [twinHeadStep, cumResidualDefect, cumVal2] at h_ih ⊢
    rw [hShift]
    omega

/-- Exact correspondence between Twin-Head trajectory and Syracuse / drum / valuation tracks -/
theorem twinHeadIter_tracks_trajectory (k x₀ : Nat) :
    let st := twinHeadIter k (initTwinHeadState x₀)
    st.val = syracuseIter k x₀ ∧
    st.debt = cumResidualDefect k x₀ ∧
    st.cumVal = cumVal2 k x₀ := by
  have h := twinHeadIter_tracks_aux k (initTwinHeadState x₀)
  simp only [initTwinHeadState, Nat.zero_add] at h
  exact h
/-! ### Section 4: Lemmas A, B, and C — Twin-Head Lock Sync -> ResidualCoherenceSync -> Closure -/

/-- Local helper: decoupled exponential ratio implies the affine cutoff gap -/
private theorem affine_gap_of_exp_ratio_screw (n k : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1)
    (hS : 2 ^ (cumVal2 k n) ≥ 2 * 3 ^ k)
    (hCap : 2 ^ k * n ≥ 2 * 3 ^ k) :
    (2 ^ (cumVal2 k n) - 3 ^ k) * n > affineOffset k n := by
  have hDiff : 2 ^ (cumVal2 k n) ≤ 2 * (2 ^ (cumVal2 k n) - 3 ^ k) := by
    omega
  have hStep1 :
      (2 ^ k * n) * (2 * (2 ^ (cumVal2 k n) - 3 ^ k)) =
        2 * (2 ^ k * ((2 ^ (cumVal2 k n) - 3 ^ k) * n)) := by
    calc
      (2 ^ k * n) * (2 * (2 ^ (cumVal2 k n) - 3 ^ k))
        = ((2 ^ k * n) * 2) * (2 ^ (cumVal2 k n) - 3 ^ k) := by
            rw [← Nat.mul_assoc]
      _ = (2 * (2 ^ k * n)) * (2 ^ (cumVal2 k n) - 3 ^ k) := by
            rw [Nat.mul_comm (2 ^ k * n) 2]
      _ = 2 * ((2 ^ k * n) * (2 ^ (cumVal2 k n) - 3 ^ k)) := by
            rw [Nat.mul_assoc]
      _ = 2 * (2 ^ k * (n * (2 ^ (cumVal2 k n) - 3 ^ k))) := by
            rw [Nat.mul_assoc (2 ^ k) n]
      _ = 2 * (2 ^ k * ((2 ^ (cumVal2 k n) - 3 ^ k) * n)) := by
            rw [Nat.mul_comm n (2 ^ (cumVal2 k n) - 3 ^ k)]
  have hMul1 :
      (2 ^ k * n) * 2 ^ (cumVal2 k n) ≤
        (2 ^ k * n) * (2 * (2 ^ (cumVal2 k n) - 3 ^ k)) :=
    Nat.mul_le_mul_left (2 ^ k * n) hDiff
  have hMul2 :
      (2 * 3 ^ k) * 2 ^ (cumVal2 k n) ≤
        (2 ^ k * n) * 2 ^ (cumVal2 k n) :=
    Nat.mul_le_mul_right (2 ^ (cumVal2 k n)) hCap
  have hStep2 :
      (2 * 3 ^ k) * 2 ^ (cumVal2 k n) =
        2 * (3 ^ k * 2 ^ (cumVal2 k n)) := by
    rw [Nat.mul_assoc]
  have hChain :
      2 * (3 ^ k * 2 ^ (cumVal2 k n)) ≤
        2 * (2 ^ k * ((2 ^ (cumVal2 k n) - 3 ^ k) * n)) := by
    rw [← hStep2, ← hStep1]
    exact Nat.le_trans hMul2 hMul1
  have hGe : 3 ^ k * 2 ^ (cumVal2 k n) ≤ 2 ^ k * ((2 ^ (cumVal2 k n) - 3 ^ k) * n) := by
    omega
  have hStrict : 2 ^ k * affineOffset k n < 3 ^ k * 2 ^ (cumVal2 k n) :=
    two_pow_mul_affineOffset_lt k n hk hodd
  have hMulLt : 2 ^ k * affineOffset k n < 2 ^ k * ((2 ^ (cumVal2 k n) - 3 ^ k) * n) :=
    Nat.lt_of_lt_of_le hStrict hGe
  exact Nat.lt_of_mul_lt_mul_left hMulLt

/-- TwinHeadLockSync: For any odd x₀ > 7, advancing the Twin-Head screw engine reaches a finite
    resolution step k ≥ activeWidth x₀ where 7-8 -> 9 lock firings push the Variational Head's
    cumulative valuation above 2^{S_k} ≥ 2 * 3^k inside the capacity region 2^k * x₀ ≥ 2 * 3^k. -/
def TwinHeadLockSync (x₀ : Nat) : Prop :=
  x₀ ≤ 7 ∨
    ∃ k : Nat,
      activeWidth x₀ ≤ k ∧
      2 ^ k * x₀ ≥ 2 * 3 ^ k ∧
      2 ^ (twinHeadIter k (initTwinHeadState x₀)).cumVal ≥ 2 * 3 ^ k

/-- Lemma A + B: Twin-Head 7-8 -> 9 lock resolution guarantees exponential valuation dominance
    and affine gap contraction at horizon k ≥ 1 -/
theorem twinHead_affine_gap_of_lock_sync (x₀ k : Nat) (hodd : x₀ % 2 = 1)
    (hk_ge_d : activeWidth x₀ ≤ k)
    (hCap : 2 ^ k * x₀ ≥ 2 * 3 ^ k)
    (hTwinVal : 2 ^ (twinHeadIter k (initTwinHeadState x₀)).cumVal ≥ 2 * 3 ^ k) :
    1 ≤ k ∧ (2 ^ (cumVal2 k x₀) - 3 ^ k) * x₀ > affineOffset k x₀ := by
  have hk1 : 1 ≤ k := by
    have hw1 : 1 ≤ activeWidth x₀ := by
      unfold activeWidth
      omega
    omega
  have ⟨_, _, hcum_eq⟩ := twinHeadIter_tracks_trajectory k x₀
  rw [hcum_eq] at hTwinVal
  exact ⟨hk1, affine_gap_of_exp_ratio_screw x₀ k hk1 hodd hTwinVal hCap⟩

/-- Lemma C: Constructive packaging of TwinHeadLockSync into ResidualCoherenceSync -/
theorem residualCoherence_of_twinHeadLockSync (x₀ : Nat) (hodd : x₀ % 2 = 1)
    (hTwin : TwinHeadLockSync x₀) :
    ResidualCoherenceSync x₀ := by
  cases hTwin with
  | inl hle7 => exact Or.inl hle7
  | inr hex =>
    obtain ⟨k, hk_ge_d, hCap, hTwinVal⟩ := hex
    obtain ⟨hk1, hgap⟩ := twinHead_affine_gap_of_lock_sync x₀ k hodd hk_ge_d hCap hTwinVal
    exact Or.inr ⟨k, hk1, hgap⟩

/-- Complete synthesis closure from TwinHeadLockSync via collatz_closed_of_residual_coherence -/
theorem collatz_closed_of_twinHeadLockSync
    (hTwinAll : ∀ x₀ : Nat, 1 ≤ x₀ → x₀ % 2 = 1 → TwinHeadLockSync x₀) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 :=
  collatz_closed_of_residual_coherence
    (fun x₀ _hx hodd => residualCoherence_of_twinHeadLockSync x₀ hodd (hTwinAll x₀ _hx hodd))

#print axioms lockScaleNine_iff_val2_ge_three
#print axioms twinHeadStep_lock9_val2_gain
#print axioms twinHeadStep_screwPhase_nonstationary
#print axioms twinHeadIter_tracks_trajectory
#print axioms twinHead_affine_gap_of_lock_sync
#print axioms residualCoherence_of_twinHeadLockSync
#print axioms collatz_closed_of_twinHeadLockSync

end ZeroRegimentScrewState
