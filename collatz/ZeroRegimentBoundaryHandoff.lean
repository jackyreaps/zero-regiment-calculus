/-
  collatz/ZeroRegimentBoundaryHandoff.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Boundary Handoff Identity (m -> 0), Cumulative Valuation Gain S_m = m + w,
  and Valuation-Debt Budget Under Sustained 2^{S_k} < 2 * 3^k.
  Axiom Audit Target: [propext, Classical.choice, Quot.sound]
  Author: James Dean (JackyReaps)
-/
import ZeroRegimentFuelDescent

namespace ZeroRegimentBoundaryHandoff

open ZeroRegimentHypercube
open ZeroRegimentAffineCutoff
open ZeroRegimentCarrySync
open ZeroRegimentFuelDescent
open CollatzTransducer

/-! ### Section 0: Additive Decomposition of `cumVal2` -/

theorem cumVal2_add (a b n : Nat) :
    cumVal2 (a + b) n = cumVal2 a n + cumVal2 b (syracuseIter a n) := by
  induction a generalizing n with
  | zero =>
    rw [Nat.zero_add, syracuseIter_zero]
    simp only [cumVal2, Nat.zero_add]
  | succ a ih =>
    have hShift : syracuseIter (a + 1) n = syracuseIter a (syracuse n) :=
      repeat_succ_apply syrNext a n
    have hAdd : a + 1 + b = (a + b) + 1 := by omega
    rw [hAdd, hShift]
    simp only [cumVal2]
    rw [ih (syracuse n), Nat.add_assoc]

/-! ### Section 1: Exact Boundary Handoff (m → 0) -/

theorem val2_eq_zero_of_odd' (m : Nat) (hodd : m % 2 = 1) : val2 m = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    unfold val2
    simp [hodd]

theorem val2_eq_one_of_mod4_two' (m : Nat) (hmod : m % 4 = 2) : val2 m = 1 := by
  have hm_eq : m = 2 * (m / 2) := by omega
  have hhalf_odd : (m / 2) % 2 = 1 := by omega
  rw [hm_eq, val2_two_mul (m / 2) (by omega), val2_eq_zero_of_odd' (m / 2) hhalf_odd]

/-- Single spine step on n = 2^(m+1) * q - 1 (with m ≥ 1) preserves form 2^m * (3*q) - 1 -/
theorem spine_single_step_form (m q : Nat) (hm : 1 ≤ m) (hq : q % 2 = 1) :
    val2 (3 * (2 ^ (m + 1) * q - 1) + 1) = 1 ∧
      syracuse (2 ^ (m + 1) * q - 1) = 2 ^ m * (3 * q) - 1 := by
  have hLinear1 : 2 ^ (m + 1) * q = 2 * (2 ^ m * q) := by
    rw [Nat.pow_succ', Nat.mul_assoc]
  have hLinear2 : 2 ^ m * (3 * q) = 3 * (2 ^ m * q) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) 3, Nat.mul_assoc]
  have hpow_m_ge2 : 2 ≤ 2 ^ m := by
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    have h2 : 2 ^ 1 = 2 := rfl
    omega
  have hX_ge2 : 2 ≤ 2 ^ m * q := by
    have hq1 : 1 ≤ q := by omega
    calc 2 = 2 * 1 := rfl
      _ ≤ 2 ^ m * q := Nat.mul_le_mul hpow_m_ge2 hq1
  have hX_even : (2 ^ m * q) % 2 = 0 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have h2dvd : 2 ^ m * q = 2 * (2 ^ (m - 1) * q) := by
      calc 2 ^ m * q
          = 2 ^ ((m - 1) + 1) * q := by rw [← hm_eq]
        _ = (2 * 2 ^ (m - 1)) * q := by rw [Nat.pow_succ']
        _ = 2 * (2 ^ (m - 1) * q) := by rw [Nat.mul_assoc]
    omega
  rw [hLinear1, hLinear2]
  have hmod4 : (3 * (2 * (2 ^ m * q) - 1) + 1) % 4 = 2 := by
    omega
  have hv : val2 (3 * (2 * (2 ^ m * q) - 1) + 1) = 1 :=
    val2_eq_one_of_mod4_two' _ hmod4
  have hodd_n : (2 * (2 ^ m * q) - 1) % 2 = 1 := by omega
  have hstep := two_pow_val2_mul_syracuse (2 * (2 ^ m * q) - 1) hodd_n
  rw [hv, Nat.pow_one] at hstep
  refine ⟨hv, ?_⟩
  omega

/-- After m - 1 spine steps from n = 2^m * q - 1 (m ≥ 1, q odd), we reach 2 * (3^(m-1) * q) - 1 -/
theorem spine_prefix_exact (m q : Nat) (hm : 1 ≤ m) (hq : q % 2 = 1) :
    syracuseIter (m - 1) (2 ^ m * q - 1) = 2 * (3 ^ (m - 1) * q) - 1 ∧
      cumVal2 (m - 1) (2 ^ m * q - 1) = m - 1 := by
  induction m generalizing q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceSubDiff, syracuseIter_zero, cumVal2, Nat.pow_zero, Nat.pow_one,
        Nat.one_mul, Nat.mul_one]
      exact ⟨trivial, trivial⟩
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have h3q_odd : (3 * q) % 2 = 1 := by omega
      have ⟨hv1, hsyr1⟩ := spine_single_step_form (k' + 1) q hk1 hq
      have ⟨hiter_ih, hcum_ih⟩ := ih (3 * q) hk1 h3q_odd
      have hSubK : (k' + 1) - 1 = k' := by omega
      have hSubKK : (k' + 1 + 1) - 1 = k' + 1 := by omega
      have hShift : syracuseIter (k' + 1) (2 ^ (k' + 1 + 1) * q - 1) =
          syracuseIter k' (syracuse (2 ^ (k' + 1 + 1) * q - 1)) :=
        repeat_succ_apply syrNext k' _
      have hCumShift : cumVal2 (k' + 1) (2 ^ (k' + 1 + 1) * q - 1) =
          val2 (3 * (2 ^ (k' + 1 + 1) * q - 1) + 1) +
            cumVal2 k' (syracuse (2 ^ (k' + 1 + 1) * q - 1)) := rfl
      rw [hSubKK, hShift, hCumShift, hsyr1, hv1]
      rw [hSubK] at hiter_ih hcum_ih
      have hPow3 : 3 ^ k' * (3 * q) = 3 ^ (k' + 1) * q := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hPow3] at hiter_ih
      exact ⟨hiter_ih, by omega⟩

/-- At the m-th step (handoff m -> 0), 2^w * T^m(n) = 3^m * q - 1 and S_m(n) = m + w with w = ν₂(3^m * q - 1) ≥ 1 -/
theorem boundary_handoff_exact (m q : Nat) (hm : 1 ≤ m) (hq : q % 2 = 1) :
    1 ≤ val2 (3 ^ m * q - 1) ∧
    2 ^ val2 (3 ^ m * q - 1) * syracuseIter m (2 ^ m * q - 1) = 3 ^ m * q - 1 ∧
    cumVal2 m (2 ^ m * q - 1) = m + val2 (3 ^ m * q - 1) := by
  have h3m_odd : (3 ^ m) % 2 = 1 := by
    clear hm
    induction m with
    | zero => decide
    | succ d ih =>
      rw [Nat.pow_succ]
      have hmul := Nat.mul_mod (3 ^ d) 3 2
      rw [ih] at hmul
      exact hmul
  have h3mq_odd : (3 ^ m * q) % 2 = 1 := by
    have hmul := Nat.mul_mod (3 ^ m) q 2
    rw [h3m_odd, hq] at hmul
    exact hmul
  have h3mq_ge3 : 3 ≤ 3 ^ m * q := by
    have h3m_ge3 : 3 ≤ 3 ^ m := by
      have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
      have h31 : 3 ^ 1 = 3 := rfl
      omega
    have hq1 : 1 ≤ q := by omega
    calc 3 = 3 * 1 := rfl
      _ ≤ 3 ^ m * q := Nat.mul_le_mul h3m_ge3 hq1
  have hw_ge1 : 1 ≤ val2 (3 ^ m * q - 1) := by
    have heven : 3 ^ m * q - 1 = 2 * ((3 ^ m * q - 1) / 2) := by omega
    rw [heven, val2_two_mul _ (by omega)]
    omega
  have ⟨hpref_iter, hpref_cum⟩ := spine_prefix_exact m q hm hq
  have hm_eq : m = (m - 1) + 1 := by omega
  have hStepM : syracuseIter m (2 ^ m * q - 1) =
      syracuse (syracuseIter (m - 1) (2 ^ m * q - 1)) := by
    have h1 := syracuseIter_add 1 (m - 1) (2 ^ m * q - 1)
    have hadd : 1 + (m - 1) = m := by omega
    rw [hadd] at h1
    exact h1
  have hCumM : cumVal2 m (2 ^ m * q - 1) =
      cumVal2 (m - 1) (2 ^ m * q - 1) +
        cumVal2 1 (syracuseIter (m - 1) (2 ^ m * q - 1)) := by
    have h1 := cumVal2_add (m - 1) 1 (2 ^ m * q - 1)
    rw [← hm_eq] at h1
    exact h1
  have h3z1 : 3 * (2 * (3 ^ (m - 1) * q) - 1) + 1 = 2 * (3 ^ m * q - 1) := by
    have hpow3 : 3 * (3 ^ (m - 1) * q) = 3 ^ m * q := by
      calc
        3 * (3 ^ (m - 1) * q)
          = (3 * 3 ^ (m - 1)) * q := by rw [← Nat.mul_assoc]
        _ = 3 ^ ((m - 1) + 1) * q := by rw [← Nat.pow_succ']
        _ = 3 ^ m * q := by rw [← hm_eq]
    omega
  have hz_odd : (2 * (3 ^ (m - 1) * q) - 1) % 2 = 1 := by omega
  have hStepZ := two_pow_val2_mul_syracuse (2 * (3 ^ (m - 1) * q) - 1) hz_odd
  have hvZ : val2 (3 * (2 * (3 ^ (m - 1) * q) - 1) + 1) = 1 + val2 (3 ^ m * q - 1) := by
    rw [h3z1, val2_two_mul _ (by omega)]
  rw [hvZ, Nat.pow_add, Nat.pow_one, Nat.mul_assoc, h3z1] at hStepZ
  have hSyrZ : 2 ^ val2 (3 ^ m * q - 1) * syracuse (2 * (3 ^ (m - 1) * q) - 1) =
      3 ^ m * q - 1 := by
    omega
  have hCum1 : cumVal2 1 (2 * (3 ^ (m - 1) * q) - 1) = 1 + val2 (3 ^ m * q - 1) := by
    simp only [cumVal2]
    omega
  rw [hStepM, hCumM, hpref_iter, hpref_cum, hCum1]
  exact ⟨hw_ge1, hSyrZ, by omega⟩
/-! ### Section 2: Valuation-Debt Budget Under Sustained 2^{S_k} < 2 * 3^k -/

/-- If n is in the automatic capacity region (2^k * n ≥ 2 * 3^k) and has not yet contracted,
    its cumulative valuation must satisfy the strict debt ceiling 2^{S_k} < 2 * 3^k -/
theorem valuation_debt_ceiling_of_noncontraction (n k : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1)
    (hCap : 2 ^ k * n ≥ 2 * 3 ^ k)
    (hNoDrop : n ≤ syracuseIter k n) :
    2 ^ (cumVal2 k n) < 2 * 3 ^ k := by
  cases Nat.lt_or_ge (2 ^ (cumVal2 k n)) (2 * 3 ^ k) with
  | inl hlt => exact hlt
  | inr hge =>
    have hlt := cutoff_of_exp_ratio n k hk hodd hge hCap
    omega

/-- Decomposition of S_k into step count k plus cumulative boundary-handoff surplus W_k:
    if S_k = k + W_k and 2^{S_k} < 2 * 3^k, then 2^{W_k} * 2^k < 2 * 3^k -/
theorem handoff_surplus_budget (k W : Nat) (hDebt : 2 ^ (k + W) < 2 * 3 ^ k) :
    2 ^ W * 2 ^ k < 2 * 3 ^ k := by
  rw [Nat.pow_add, Nat.mul_comm] at hDebt
  exact hDebt

/-- Every boundary handoff block of length m ≥ 1 increases S_k - k by w = ν₂(3^m * q - 1) ≥ 1 -/
theorem handoff_block_surplus_gain (m q : Nat) (hm : 1 ≤ m) (hq : q % 2 = 1) :
    cumVal2 m (2 ^ m * q - 1) ≥ m + 1 := by
  have ⟨hw, _, hcum⟩ := boundary_handoff_exact m q hm hq
  omega

/-- Combined Debt-Synchronization Hypothesis (`BoundaryDebtSync`):
    within horizon 3 * (activeWidth n + 2), boundary handoffs accumulate enough extra drops W
    to break the ceiling 2^{k + W} < 2 * 3^k inside the automatic capacity region -/
def BoundaryDebtSync (n : Nat) : Prop :=
  activeWidth n ≤ 3 ∨
    ∃ k : Nat,
      activeWidth n ≤ k ∧
      k ≤ 3 * (activeWidth n + 2) ∧
      2 ^ k * n ≥ 2 * 3 ^ k ∧
      2 ^ (cumVal2 k n) ≥ 2 * 3 ^ k

/-- `BoundaryDebtSync` implies `OpenRegionCarrySync` unconditionally -/
theorem open_carrySync_of_boundaryDebtSync (n : Nat) (_hgt : n > 1) (hodd : n % 2 = 1)
    (hDebtSync : BoundaryDebtSync n) :
    OpenRegionCarrySync n := by
  cases hDebtSync with
  | inl hw3 => exact Or.inl hw3
  | inr hex =>
    obtain ⟨k, hk_lo, hk_hi, hCap, hS⟩ := hex
    have hk1 : k ≥ 1 := by
      have hw1 : 1 ≤ activeWidth n := by
        unfold activeWidth
        omega
      omega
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
      two_pow_mul_affineOffset_lt k n hk1 hodd
    have hMulLt : 2 ^ k * affineOffset k n < 2 ^ k * ((2 ^ (cumVal2 k n) - 3 ^ k) * n) :=
      Nat.lt_of_lt_of_le hStrict hGe
    have hGap : (2 ^ (cumVal2 k n) - 3 ^ k) * n > affineOffset k n :=
      Nat.lt_of_mul_lt_mul_left hMulLt
    exact Or.inr ⟨k, hk_lo, hk_hi, hGap⟩

#print axioms boundary_handoff_exact
#print axioms open_carrySync_of_boundaryDebtSync

end ZeroRegimentBoundaryHandoff
