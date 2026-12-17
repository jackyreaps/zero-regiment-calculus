/-
  collatz/ZeroRegimentCarrySync.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Exponential Ratio Cutoff, Automatic Shell-Capacity Region (d ≥ 3, k ≤ d - 1),
  Base-Shell Closure (d ≤ 3), and Reduction to OpenRegionCarrySync (d ≥ 4).
  Axiom Audit Target: [propext, Quot.sound]
  Author: James Dean (JackyReaps)
-/
import ZeroRegimentAffineCutoff

namespace ZeroRegimentCarrySync

open ZeroRegimentHypercube
open ZeroRegimentAffineCutoff
open CollatzTransducer

/-! ### Section 0: Self-Contained ActiveWidth Shell Bounds -/

theorem activeWidth_lower_bound (n : Nat) (hn : 1 ≤ n) :
    2 ^ (activeWidth n - 1) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold activeWidth
    split
    · omega
    · rename_i hne
      by_cases h1 : n = 1
      · subst h1
        have hw0 : activeWidth 0 = 0 := by unfold activeWidth; simp
        rw [hw0]
        decide
      · have hdiv_pos : 1 ≤ n / 2 := by omega
        have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have h_ih := ih (n / 2) hdiv_lt hdiv_pos
        have hw_pos : 1 ≤ activeWidth (n / 2) := by
          unfold activeWidth
          split
          · omega
          · omega
        have hExp : activeWidth (n / 2) + 1 - 1 = (activeWidth (n / 2) - 1) + 1 := by omega
        rw [hExp, Nat.pow_succ]
        have hMul : 2 ^ (activeWidth (n / 2) - 1) * 2 ≤ (n / 2) * 2 :=
          Nat.mul_le_mul_right 2 h_ih
        omega

theorem activeWidth_upper_bound (n : Nat) :
    n < 2 ^ activeWidth n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold activeWidth
    split
    · rename_i h0
      subst h0
      decide
    · rename_i hne
      have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have h_ih := ih (n / 2) hdiv_lt
      rw [Nat.pow_succ]
      have hMul : (n / 2) * 2 + 1 < 2 ^ activeWidth (n / 2) * 2 := by omega
      omega

/-! ### Section 1: Theorem 1 — Exponential Ratio Cutoff -/

/-- Decoupled exponential sufficiency: 2^{S_k} ≥ 2·3^k and 2^k·n ≥ 2·3^k imply T^k(n) < n -/
theorem cutoff_of_exp_ratio (n k : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1)
    (hS : 2 ^ (cumVal2 k n) ≥ 2 * 3 ^ k)
    (hCap : 2 ^ k * n ≥ 2 * 3 ^ k) :
    syracuseIter k n < n := by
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
  have hGap : (2 ^ (cumVal2 k n) - 3 ^ k) * n > affineOffset k n :=
    Nat.lt_of_mul_lt_mul_left hMulLt
  exact shell_cutoff_descent n k hodd hGap

/-! ### Section 2: Theorem 2 — Automatic Shell-Capacity Region -/

/-- Helper: 4^k ≥ 2 * 3^k for all k ≥ 3 -/
theorem four_pow_ge_two_mul_three_pow (k : Nat) (hk : k ≥ 3) :
    4 ^ k ≥ 2 * 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases Nat.eq_or_lt_of_le hk with
    | inl heq =>
      have hk2 : k = 2 := by omega
      subst hk2
      decide
    | inr hlt =>
      have hk3 : k ≥ 3 := by omega
      have h_ih := ih hk3
      have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by
        rw [Nat.pow_succ', Nat.mul_comm]
      have h3 : 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by
        rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_comm 2 3, Nat.mul_assoc]
      have hStep : 4 * (2 * 3 ^ k) ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 h_ih
      omega

/-- For odd n with d = activeWidth(n) ≥ 3 and 1 ≤ k ≤ d - 1, capacity 2^k * n ≥ 2 * 3^k holds automatically -/
theorem automatic_region_ratio (n k : Nat) (hodd : n % 2 = 1) (hd : activeWidth n ≥ 3)
    (hk1 : 1 ≤ k) (hk2 : k ≤ activeWidth n - 1) :
    2 ^ k * n ≥ 2 * 3 ^ k := by
  have hn_pos : 1 ≤ n := by omega
  have hShell : 2 ^ (activeWidth n - 1) ≤ n := activeWidth_lower_bound n hn_pos
  have hk_le_n : 2 ^ k ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk2) hShell
  cases Nat.lt_or_ge k 3 with
  | inl hk_lt3 =>
    have hn_ge4 : 4 ≤ n := by
      have h4 : 2 ^ 2 ≤ 2 ^ (activeWidth n - 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      exact Nat.le_trans h4 hShell
    have hn_ge5 : 5 ≤ n := by omega
    cases Nat.eq_or_lt_of_le hk1 with
    | inl hk_eq1 =>
      subst hk_eq1
      simp only [Nat.pow_one]
      omega
    | inr hk_gt1 =>
      have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      have h22 : 2 ^ 2 = 4 := rfl
      have h32 : 3 ^ 2 = 9 := rfl
      rw [h22, h32]
      omega
  | inr hk_ge3 =>
    have hMul : 2 ^ k * 2 ^ k ≤ 2 ^ k * n := Nat.mul_le_mul_left (2 ^ k) hk_le_n
    have h4pow : 2 ^ k * 2 ^ k = 4 ^ k := by
      rw [← Nat.mul_pow]
    have h4ge := four_pow_ge_two_mul_three_pow k hk_ge3
    omega
/-! ### Section 3: Explicit Base-Shell Closure (d ≤ 3) -/

/-- Helper: every odd n > 1 with activeWidth n ≤ 3 lies in {3, 5, 7} -/
theorem odd_of_activeWidth_le_three (n : Nat) (hgt : n > 1) (hodd : n % 2 = 1)
    (hw : activeWidth n ≤ 3) :
    n = 3 ∨ n = 5 ∨ n = 7 := by
  have hn_lt : n < 2 ^ activeWidth n := activeWidth_upper_bound n
  have hpow_le : 2 ^ activeWidth n ≤ 2 ^ 3 :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
  have h8 : 2 ^ 3 = 8 := rfl
  omega

/-- Every odd n > 1 with activeWidth n ≤ 3 satisfies ThreeBlockCarrySync n -/
theorem base_shells_carrySync (n : Nat) (hgt : n > 1) (hodd : n % 2 = 1)
    (hw : activeWidth n ≤ 3) :
    ThreeBlockCarrySync n := by
  rcases odd_of_activeWidth_le_three n hgt hodd hw with rfl | rfl | rfl
  · -- Case n = 3: witness k = 2
    refine ⟨2, by omega, ?_, ?_⟩
    · have hw3 : activeWidth 3 = 2 := by
        simp only [activeWidth]
        decide
      omega
    · simp only [cumVal2, affineOffset, syracuse, syrNext, val2]
      decide
  · -- Case n = 5: witness k = 1
    refine ⟨1, by omega, ?_, ?_⟩
    · have hw5 : activeWidth 5 = 3 := by
        simp only [activeWidth]
        decide
      omega
    · simp only [cumVal2, affineOffset, syracuse, syrNext, val2]
      decide
  · -- Case n = 7: witness k = 4
    refine ⟨4, by omega, ?_, ?_⟩
    · have hw7 : activeWidth 7 = 3 := by
        simp only [activeWidth]
        decide
      omega
    · simp only [cumVal2, affineOffset, syracuse, syrNext, val2]
      decide

/-! ### Section 4: Reduction to Open-Region Carry Synchronization (d ≥ 4) -/

/-- Bounded-horizon synchronization restricted to higher shells d = activeWidth n ≥ 4 -/
def OpenRegionCarrySync (n : Nat) : Prop :=
  activeWidth n ≤ 3 ∨
    ∃ k : Nat,
      activeWidth n ≤ k ∧
      k ≤ 3 * (activeWidth n + 2) ∧
      (2 ^ (cumVal2 k n) - 3 ^ k) * n > affineOffset k n

/-- OpenRegionCarrySync implies ThreeBlockCarrySync for every odd n > 1 -/
theorem carrySync_of_open_carrySync (n : Nat) (hgt : n > 1) (hodd : n % 2 = 1)
    (hOpen : OpenRegionCarrySync n) :
    ThreeBlockCarrySync n := by
  cases hOpen with
  | inl hw_le3 =>
    exact base_shells_carrySync n hgt hodd hw_le3
  | inr hex =>
    obtain ⟨k, hk_ge_w, hk_le_bound, hgap⟩ := hex
    have hw_ge1 : 1 ≤ activeWidth n := by
      cases hw_zero : activeWidth n with
      | zero =>
        have hn_lt : n < 2 ^ activeWidth n := activeWidth_upper_bound n
        rw [hw_zero] at hn_lt
        omega
      | succ _ => omega
    exact ⟨k, Nat.le_trans hw_ge1 hk_ge_w, hk_le_bound, hgap⟩

/-- Conditional well-founded closure reduced to OpenRegionCarrySync (d ≥ 4) -/
theorem collatz_closed_of_open_carrySync
    (hOpen : ∀ n : Nat, n > 1 → n % 2 = 1 → OpenRegionCarrySync n) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 := by
  apply collatz_closed_of_carrySync
  intro n hgt hodd
  exact carrySync_of_open_carrySync n hgt hodd (hOpen n hgt hodd)

#print axioms collatz_closed_of_open_carrySync

end ZeroRegimentCarrySync
