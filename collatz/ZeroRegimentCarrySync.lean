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

/-! ### Section 0: Self-Contained ActiveWidth Shell Bounds (activeWidth n = n.log2 + 1) -/

theorem activeWidth_lower_bound (n : Nat) (hn : 1 ≤ n) :
    2 ^ (activeWidth n - 1) ≤ n := by
  unfold activeWidth
  have hSub : n.log2 + 1 - 1 = n.log2 := by omega
  rw [hSub]
  exact Nat.log2_self_le (by omega)

theorem activeWidth_upper_bound (n : Nat) :
    n < 2 ^ activeWidth n := by
  unfold activeWidth
  exact Nat.lt_log2_self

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
private theorem log2_three_eq : Nat.log2 3 = 1 := by
  have hlo : 2 ^ (Nat.log2 3) ≤ 3 := Nat.log2_self_le (by decide)
  have hhi : 3 < 2 ^ (Nat.log2 3 + 1) := Nat.lt_log2_self
  cases h : Nat.log2 3 with
  | zero =>
    have hhi0 : 3 < 2 ^ 1 := by simpa [h] using hhi
    omega
  | succ d =>
    cases d with
    | zero => rfl
    | succ d' =>
      have hlo2 : 2 ^ (d' + 2) ≤ 3 := by simpa [h] using hlo
      have hge4 : 2 ^ 2 ≤ 2 ^ (d' + 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ d' + 2)
      have h4 : 2 ^ 2 = 4 := rfl
      omega

private theorem log2_five_eq : Nat.log2 5 = 2 := by
  have hlo : 2 ^ (Nat.log2 5) ≤ 5 := Nat.log2_self_le (by decide)
  have hhi : 5 < 2 ^ (Nat.log2 5 + 1) := Nat.lt_log2_self
  cases h : Nat.log2 5 with
  | zero =>
    have hhi0 : 5 < 2 ^ 1 := by simpa [h] using hhi
    omega
  | succ d =>
    cases d with
    | zero =>
      have hhi1 : 5 < 2 ^ 2 := by simpa [h] using hhi
      omega
    | succ d' =>
      cases d' with
      | zero => rfl
      | succ d'' =>
        have hlo3 : 2 ^ (d'' + 3) ≤ 5 := by simpa [h] using hlo
        have hge8 : 2 ^ 3 ≤ 2 ^ (d'' + 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ d'' + 3)
        have h8 : 2 ^ 3 = 8 := rfl
        omega

private theorem log2_seven_eq : Nat.log2 7 = 2 := by
  have hlo : 2 ^ (Nat.log2 7) ≤ 7 := Nat.log2_self_le (by decide)
  have hhi : 7 < 2 ^ (Nat.log2 7 + 1) := Nat.lt_log2_self
  cases h : Nat.log2 7 with
  | zero =>
    have hhi0 : 7 < 2 ^ 1 := by simpa [h] using hhi
    omega
  | succ d =>
    cases d with
    | zero =>
      have hhi1 : 7 < 2 ^ 2 := by simpa [h] using hhi
      omega
    | succ d' =>
      cases d' with
      | zero => rfl
      | succ d'' =>
        have hlo3 : 2 ^ (d'' + 3) ≤ 7 := by simpa [h] using hlo
        have hge8 : 2 ^ 3 ≤ 2 ^ (d'' + 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ d'' + 3)
        have h8 : 2 ^ 3 = 8 := rfl
        omega
