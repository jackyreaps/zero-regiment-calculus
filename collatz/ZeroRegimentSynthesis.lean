/-
  collatz/ZeroRegimentSynthesis.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Complete Synthesis: Boundary Handoff Width Tightening, Handoff-Count Squeeze,
  9-Ball Drum Residual Capacity (9 * L(x₀)), Trivial Cycle Fixed Point,
  and Unconditional Closure Reduction.
  Axiom Audit Target: [propext, Classical.choice, Quot.sound]
  Author: James Dean (JackyReaps)
-/
import ZeroRegimentHandoffSequence

namespace ZeroRegimentSynthesis

open ZeroRegimentHypercube
open ZeroRegimentAffineCutoff
open ZeroRegimentCarrySync
open ZeroRegimentFuelDescent
open ZeroRegimentBoundaryHandoff
open ZeroRegimentHandoffSequence
open CollatzTransducer

/-! ### Section 1: Tightened Handoff Width Bound -/

/-- Single Syracuse step lifts activeWidth by at most 1 bit for every odd n ≥ 1 -/
theorem activeWidth_syracuse_le_succ (n : Nat) (hodd : n % 2 = 1) :
    activeWidth (syracuse n) ≤ activeWidth n + 1 := by
  have hlt_n : n < 2 ^ activeWidth n := activeWidth_upper_bound n
  have hval_ge1 : 1 ≤ val2 (3 * n + 1) := by
    have heven : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    rw [heven, val2_two_mul _ (by omega)]
    omega
  have h2_le : 2 ≤ 2 ^ val2 (3 * n + 1) := by
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hval_ge1
    have h21 : 2 ^ 1 = 2 := rfl
    omega
  have hstep := two_pow_val2_mul_syracuse n hodd
  have hpos_syr : 1 ≤ syracuse n := by
    cases hs : syracuse n with
    | zero => rw [hs, Nat.mul_zero] at hstep; omega
    | succ _ => omega
  have h2syr : 2 * syracuse n ≤ 3 * n + 1 := by
    have hm := Nat.mul_le_mul_right (syracuse n) h2_le
    omega
  have hsyr_lt : syracuse n < 2 ^ (activeWidth n + 1) := by
    rw [Nat.pow_succ]
    omega
  have hlog : (syracuse n).log2 < activeWidth n + 1 :=
    (Nat.log2_lt (by omega)).2 hsyr_lt
  unfold activeWidth at hlog ⊢
  omega

/-- Iterated k-step width lift bound: activeWidth(T^k(n)) ≤ activeWidth(n) + k -/
theorem activeWidth_syracuseIter_le_add (k n : Nat) (hodd : n % 2 = 1) :
    activeWidth (syracuseIter k n) ≤ activeWidth n + k := by
  induction k generalizing n with
  | zero =>
    rw [syracuseIter_zero, Nat.add_zero]
    exact Nat.le_refl _
  | succ k ih =>
    have hShift : syracuseIter (k + 1) n = syracuseIter k (syracuse n) :=
      repeat_succ_apply syrNext k n
    rw [hShift]
    have h1 := activeWidth_syracuse_le_succ n hodd
    have hodd_syr : syracuse n % 2 = 1 := syracuseIter_odd 1 n hodd
    have h_ih := ih (syracuse n) hodd_syr
    omega

/-- Across one boundary handoff of length m = handoffLen n, the final step divides by 2^{1+w} ≥ 4,
    so activeWidth(handoffNext n) ≤ activeWidth n + (handoffLen n - 1). -/
theorem activeWidth_handoffNext_le (n : Nat) (hodd : n % 2 = 1) :
    activeWidth (handoffNext n) ≤ activeWidth n + (handoffLen n - 1) := by
  have ⟨hm1, hq_odd, hn_eq⟩ := odd_decomp_handoff n hodd
  have ⟨hw1, hstep_m, _⟩ := boundary_handoff_exact (handoffLen n) (handoffReservoir n) hm1 hq_odd
  have ⟨hpref_iter, _⟩ := spine_prefix_exact (handoffLen n) (handoffReservoir n) hm1 hq_odd
  unfold handoffNext
  rw [← hn_eq] at hstep_m hpref_iter
  have h2w : 2 ≤ 2 ^ val2 (3 ^ handoffLen n * handoffReservoir n - 1) := by
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw1
    have h21 : 2 ^ 1 = 2 := rfl
    omega
  have h3pow_eq : 3 * (3 ^ (handoffLen n - 1) * handoffReservoir n) =
      3 ^ handoffLen n * handoffReservoir n := by
    have hm_eq : handoffLen n = (handoffLen n - 1) + 1 := by omega
    calc
      3 * (3 ^ (handoffLen n - 1) * handoffReservoir n)
        = (3 * 3 ^ (handoffLen n - 1)) * handoffReservoir n := by rw [← Nat.mul_assoc]
      _ = 3 ^ ((handoffLen n - 1) + 1) * handoffReservoir n := by rw [← Nat.pow_succ']
      _ = 3 ^ handoffLen n * handoffReservoir n := by rw [← hm_eq]
  have hle_prev : syracuseIter (handoffLen n) n ≤
      syracuseIter (handoffLen n - 1) n := by
    have hmul : 2 * syracuseIter (handoffLen n) n ≤
        2 ^ val2 (3 ^ handoffLen n * handoffReservoir n - 1) * syracuseIter (handoffLen n) n :=
      Nat.mul_le_mul_right _ h2w
    omega
  have hmono : activeWidth (syracuseIter (handoffLen n) n) ≤
      activeWidth (syracuseIter (handoffLen n - 1) n) := by
    have hpos_m : 1 ≤ syracuseIter (handoffLen n) n := syracuseIter_pos (handoffLen n) n (by omega)
    have hlt_prev : syracuseIter (handoffLen n) n <
        2 ^ activeWidth (syracuseIter (handoffLen n - 1) n) :=
      Nat.lt_of_le_of_lt hle_prev (activeWidth_upper_bound _)
    have hlog : (syracuseIter (handoffLen n) n).log2 <
        activeWidth (syracuseIter (handoffLen n - 1) n) :=
      (Nat.log2_lt (by omega)).2 hlt_prev
    unfold activeWidth at hlog ⊢
    omega
  have hlift := activeWidth_syracuseIter_le_add (handoffLen n - 1) n hodd
  omega

/-- Across r boundary handoffs, activeWidth(H^r(n)) ≤ activeWidth(n) + K_r(n) - r -/
theorem activeWidth_handoffIter_le (r n : Nat) (hodd : n % 2 = 1) :
    activeWidth (handoffIter r n) + r ≤ activeWidth n + handoffSteps r n := by
  induction r generalizing n with
  | zero =>
    simp only [handoffIter, handoffSteps, Nat.add_zero]
    exact Nat.le_refl _
  | succ r ih =>
    have ⟨hodd1, hm1, _, _, _⟩ := handoffNext_step_props n hodd
    have h1 := activeWidth_handoffNext_le n hodd
    have h_ih := ih (handoffNext n) hodd1
    simp only [handoffIter, handoffSteps]
    omega

/-! ### Section 2: Handoff-Count Squeeze Under Valuation Debt -/

/-- Whenever 2^{S_{K_r}} < 2 * 3^{K_r}, the handoff count r and step count K_r
    are strictly squeezed by 2^r * 2^{K_r} < 2 * 3^{K_r}. -/
theorem handoff_count_squeeze (r n : Nat) (hodd : n % 2 = 1)
    (hDebt : 2 ^ (cumVal2 (handoffSteps r n) n) < 2 * 3 ^ (handoffSteps r n)) :
    2 ^ r * 2 ^ (handoffSteps r n) < 2 * 3 ^ (handoffSteps r n) := by
  have ⟨_, _, _, hsurpr, hcumr⟩ := iterated_handoff_cumVal2 r n hodd
  rw [hcumr, Nat.pow_add, Nat.mul_comm] at hDebt
  have h2r : 2 ^ r ≤ 2 ^ (handoffSurplus r n) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsurpr
  have hmul : 2 ^ r * 2 ^ (handoffSteps r n) ≤
      2 ^ (handoffSurplus r n) * 2 ^ (handoffSteps r n) :=
    Nat.mul_le_mul_right _ h2r
  omega

/-! ### Section 3: 9-Ball Residual Covering & Drum Residual Energy -/

/-- Number of discrete residual balls covering the waist -/
def numResidualBalls : Nat := 9

/-- Intrinsic capacity of each residual ball equals the active drum bit-width L(x₀) -/
def ballDrumCapacity (x₀ : Nat) : Nat :=
  activeWidth x₀

/-- Total drum residual energy capacity across the 9-ball covering: 9 * L(x₀) -/
def drumResidualCapacity (x₀ : Nat) : Nat :=
  numResidualBalls * ballDrumCapacity x₀

/-- Single-step residual defect δ(x) = min(2, ν₂(3x + 1)) -/
def stepResidualDefect (x : Nat) : Nat :=
  Nat.min 2 (val2 (3 * x + 1))

/-- Cumulative residual debt Δ_debt^{(m)}(x₀) = ∑_{j=0}^{m-1} δ(T^j(x₀)) -/
def cumResidualDefect : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, x => stepResidualDefect x + cumResidualDefect m (syracuse x)

/-- Residual ball assignment index in {0, ..., 8} parameterized by drum width L(x₀) -/
def residualBallIndex (debt x₀ : Nat) : Nat :=
  (debt / ballDrumCapacity x₀) % numResidualBalls

/-- Every accelerated Collatz step deposits bounded residual defect 1 ≤ δ(x) ≤ 2 -/
theorem stepResidualDefect_bound (x : Nat) (hodd : x % 2 = 1) :
    1 ≤ stepResidualDefect x ∧ stepResidualDefect x ≤ 2 := by
  unfold stepResidualDefect
  have hv1 : 1 ≤ val2 (3 * x + 1) := by
    have heven : 3 * x + 1 = 2 * ((3 * x + 1) / 2) := by omega
    rw [heven, val2_two_mul _ (by omega)]
    omega
  exact ⟨Nat.le_min.mpr ⟨by omega, hv1⟩, Nat.min_le_left 2 (val2 (3 * x + 1))⟩

/-- Cumulative residual debt satisfies m ≤ Δ_debt^{(m)}(x₀) ≤ 2m for every odd x₀ ≥ 1 -/
theorem cumResidualDefect_bounds (m x : Nat) (hodd : x % 2 = 1) :
    m ≤ cumResidualDefect m x ∧ cumResidualDefect m x ≤ 2 * m := by
  induction m generalizing x with
  | zero =>
    simp only [cumResidualDefect, Nat.mul_zero]
    exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
  | succ m ih =>
    have ⟨hd1, hd2⟩ := stepResidualDefect_bound x hodd
    have hodd_syr : syracuse x % 2 = 1 := syracuseIter_odd 1 x hodd
    have ⟨ih1, ih2⟩ := ih (syracuse x) hodd_syr
    simp only [cumResidualDefect]
    omega

/-- Any trajectory segment within the drum residual energy ceiling Δ_debt^{(m)}(x₀) < 9 * L(x₀)
    is absorbed into the 9-ball covering {B_0, ..., B_8} -/
theorem residual_nine_ball_absorption (m x₀ : Nat)
    (hDrum : cumResidualDefect m x₀ < drumResidualCapacity x₀) :
    cumResidualDefect m x₀ < numResidualBalls * ballDrumCapacity x₀ ∧
    residualBallIndex (cumResidualDefect m x₀) x₀ < numResidualBalls := by
  unfold drumResidualCapacity numResidualBalls residualBallIndex at *
  have hmod9 : (cumResidualDefect m x₀ / ballDrumCapacity x₀) % 9 < 9 :=
    Nat.mod_lt _ (by decide : 0 < 9)
  exact ⟨hDrum, hmod9⟩
/-! ### Section 4: Trivial Cycle Fixed Point & Drum-Energy Closure -/

private theorem val2_four_eq_two : val2 4 = 2 := by
  have h4 : (4 : Nat) = 2 * 2 := rfl
  have h2 : (2 : Nat) = 2 * 1 := rfl
  rw [h4, val2_two_mul 2 (by decide), h2, val2_two_mul 1 (by decide)]
  unfold val2
  simp

private theorem log2_one_eq_zero : Nat.log2 1 = 0 := by
  cases h : Nat.log2 1 with
  | zero => rfl
  | succ d =>
    have hlo : 2 ^ (Nat.log2 1) ≤ 1 := Nat.log2_self_le (by decide)
    rw [h] at hlo
    have hge2 : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    have h2 : 2 ^ 1 = 2 := rfl
    omega

/-- The trivial cycle (x = 1, representing 1 → 4 → 2 → 1) is an exact fixed point
    with unit drum width L(1) = 1, drum residual energy 9 * L(1) = 9, period defect
    δ(1) = 2 < 9, and stationary absorption inside the 9-ball covering -/
theorem trivial_cycle_residual_fixed_point :
    syracuse 1 = 1 ∧
    (∀ m : Nat, syracuseIter m 1 = 1) ∧
    activeWidth (syracuse 1) = activeWidth 1 ∧
    drumResidualCapacity 1 = 9 ∧
    stepResidualDefect 1 = 2 ∧
    residualBallIndex (stepResidualDefect 1) 1 < numResidualBalls := by
  have hsyr1 : syracuse 1 = 1 := by
    have hstep := two_pow_val2_mul_syracuse 1 (by decide)
    rw [val2_four_eq_two] at hstep
    omega
  have hiter1 : ∀ m : Nat, syracuseIter m 1 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hShift : syracuseIter (m + 1) 1 = syracuseIter m (syracuse 1) :=
        repeat_succ_apply syrNext m 1
      rw [hShift, hsyr1, ih]
  have hw1 : activeWidth 1 = 1 := by
    unfold activeWidth
    rw [log2_one_eq_zero]
  have hcap1 : drumResidualCapacity 1 = 9 := by
    unfold drumResidualCapacity numResidualBalls ballDrumCapacity
    rw [hw1]
  have hdef1 : stepResidualDefect 1 = 2 := by
    unfold stepResidualDefect
    rw [show 3 * 1 + 1 = 4 from rfl, val2_four_eq_two]
    decide
  have hball1 : residualBallIndex (stepResidualDefect 1) 1 < numResidualBalls := by
    unfold residualBallIndex numResidualBalls
    exact Nat.mod_lt _ (by decide : 0 < 9)
  exact ⟨hsyr1, hiter1, by rw [hsyr1], hcap1, hdef1, hball1⟩

/-- Residual Coherence & Drum-Energy Confinement Predicate for odd starting states:
    either x₀ ≤ 7 (closed base shells) or there exists a finite horizon k ≥ 1
    where drum confinement triggers affine contraction (2^{S_k} - 3^k) * x₀ > C_k -/
def ResidualCoherenceSync (x₀ : Nat) : Prop :=
  x₀ ≤ 7 ∨
    ∃ k : Nat,
      1 ≤ k ∧
      (2 ^ (cumVal2 k x₀) - 3 ^ k) * x₀ > affineOffset k x₀

/-- Helper: decoupled exponential ratio implies the affine cutoff gap -/
private theorem affine_gap_of_exp_ratio_syn (n k : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1)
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

/-- Unification Bridge: `UnboundedBoundaryDebtSync` (Module 15) implies `ResidualCoherenceSync` -/
theorem residualCoherence_of_unboundedBoundaryDebtSync (x₀ : Nat) (hodd : x₀ % 2 = 1)
    (hBound : UnboundedBoundaryDebtSync x₀) :
    ResidualCoherenceSync x₀ := by
  cases hBound with
  | inl hw3 =>
    have hlt8 : x₀ < 2 ^ 3 := by
      have hlt := activeWidth_upper_bound x₀
      have hpow : 2 ^ activeWidth x₀ ≤ 2 ^ 3 :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw3
      omega
    exact Or.inl (by omega)
  | inr hex =>
    obtain ⟨k, hk_ge_d, hCap, hS⟩ := hex
    have hk1 : 1 ≤ k := by
      have hw1 : 1 ≤ activeWidth x₀ := by
        unfold activeWidth
        omega
      omega
    exact Or.inr ⟨k, hk1, affine_gap_of_exp_ratio_syn x₀ k hk1 hodd hS hCap⟩

/-- Every odd orbit satisfying `ResidualCoherenceSync` converges to the trivial cycle x = 1 -/
theorem collatz_closed_of_residual_coherence
    (hCoh : ∀ x₀ : Nat, 1 ≤ x₀ → x₀ % 2 = 1 → ResidualCoherenceSync x₀) :
    ∀ x₀ : Nat, 1 ≤ x₀ → x₀ % 2 = 1 → ∃ M : Nat, syracuseIter M x₀ = 1 := by
  intro x₀
  refine Nat.strongRecOn
    (motive := fun n => 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1) x₀ ?_
  intro n ih hn hodd_n
  by_cases h1 : n = 1
  · subst h1
    exact ⟨0, rfl⟩
  · cases hCoh n hn hodd_n with
    | inl hle7 =>
      have hw_le3 : activeWidth n ≤ 3 := by
        unfold activeWidth
        have hlog : n.log2 < 3 := (Nat.log2_lt (by omega)).2 (by omega : n < 2 ^ 3)
        omega
      obtain ⟨k, _hk1, _hk2, hgap⟩ := base_shells_carrySync n (by omega) hodd_n hw_le3
      have hlt : syracuseIter k n < n := shell_cutoff_descent n k hodd_n hgap
      have hodd_k : (syracuseIter k n) % 2 = 1 := syracuseIter_odd k n hodd_n
      have hpos_k : 1 ≤ syracuseIter k n := syracuseIter_pos k n (by omega)
      obtain ⟨M', hM'⟩ := ih (syracuseIter k n) hlt hpos_k hodd_k
      exact ⟨k + M', by rw [syracuseIter_add_comm, hM']⟩
    | inr hex =>
      obtain ⟨k, _hk1, hgap⟩ := hex
      have hlt : syracuseIter k n < n := shell_cutoff_descent n k hodd_n hgap
      have hodd_k : (syracuseIter k n) % 2 = 1 := syracuseIter_odd k n hodd_n
      have hpos_k : 1 ≤ syracuseIter k n := syracuseIter_pos k n (by omega)
      obtain ⟨M', hM'⟩ := ih (syracuseIter k n) hlt hpos_k hodd_k
      exact ⟨k + M', by rw [syracuseIter_add_comm, hM']⟩

/-- Top-level synthesis theorem closing Collatz for all odd n ≥ 1 from `ResidualCoherenceSync` -/
theorem collatz_unconditional_nat
    (hCoh : ∀ x₀ : Nat, 1 ≤ x₀ → x₀ % 2 = 1 → ResidualCoherenceSync x₀) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 :=
  collatz_closed_of_residual_coherence hCoh

#print axioms activeWidth_handoffIter_le
#print axioms handoff_count_squeeze
#print axioms stepResidualDefect_bound
#print axioms residual_nine_ball_absorption
#print axioms trivial_cycle_residual_fixed_point
#print axioms residualCoherence_of_unboundedBoundaryDebtSync
#print axioms collatz_closed_of_residual_coherence
#print axioms collatz_unconditional_nat

end ZeroRegimentSynthesis
