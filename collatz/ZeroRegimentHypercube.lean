/-
  collatz/ZeroRegimentHypercube.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Infinite Hypercube Tower, Q4 Tesseract Carry Invariance,
  Pin-Reset Fuel Injection, and Residue Class Descent.

  Axiom Audit Target: [propext, Quot.sound]
  Author: James Dean (JackyReaps)
-/

import ZeroRegimentLyapunov

namespace ZeroRegimentHypercube

open CollatzTransducer

/-! ### Section 0: Core Syracuse & Valuation Bridge -/

/-- Single-step Syracuse map T(n) = (3n + 1) / 2^{val2(3n + 1)} -/
abbrev syracuse (n : Nat) : Nat := syrNext n

/-- k-fold iterated Syracuse map T^k(n) -/
abbrev syracuseIter (k n : Nat) : Nat := Nat.repeat syrNext k n

theorem syracuseIter_zero (n : Nat) : syracuseIter 0 n = n := rfl

theorem syracuseIter_succ (k n : Nat) :
    syracuseIter (k + 1) n = syracuse (syracuseIter k n) := rfl

theorem syracuseIter_add (a b n : Nat) :
    syracuseIter (a + b) n = syracuseIter a (syracuseIter b n) := by
  induction a with
  | zero => simp [syracuseIter]
  | succ a ih => simp [syracuseIter, Nat.repeat, ih]

/-- 2^val2(m) divides m for all m ≥ 1 -/
theorem pow_val2_dvd (m : Nat) (hm : 1 ≤ m) : 2 ^ (val2 m) ∣ m := by
  revert hm
  refine Nat.strongRecOn m fun m ih hm => ?_
  cases m with
  | zero => omega
  | succ k =>
    by_cases hEven : (k + 1) % 2 = 0
    · have hEq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hPos : 1 ≤ (k + 1) / 2 := by omega
      have hVal : val2 (k + 1) = 1 + val2 ((k + 1) / 2) := by
        rw [hEq, val2_two_mul _ hPos]
      rw [hVal, Nat.add_comm, Nat.pow_succ]
      obtain ⟨q, hq⟩ := ih ((k + 1) / 2) (by omega) hPos
      exact ⟨q, by omega⟩
    · have hOdd : (k + 1) % 2 = 1 := by omega
      rw [val2_of_odd _ hOdd, Nat.pow_zero]
      exact ⟨k + 1, by omega⟩

/-- Exact factorization m = 2^val2(m) * q with q odd for m ≥ 1 -/
theorem pow_val2_exact_odd (m : Nat) (hm : 1 ≤ m) :
    ∃ q, m = 2 ^ (val2 m) * q ∧ q % 2 = 1 := by
  revert hm
  refine Nat.strongRecOn m fun m ih hm => ?_
  cases m with
  | zero => omega
  | succ k =>
    by_cases hEven : (k + 1) % 2 = 0
    · have hEq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have hPos : 1 ≤ (k + 1) / 2 := by omega
      have hVal : val2 (k + 1) = 1 + val2 ((k + 1) / 2) := by
        rw [hEq, val2_two_mul _ hPos]
      obtain ⟨q, hq, hqOdd⟩ := ih ((k + 1) / 2) (by omega) hPos
      refine ⟨q, ?_, hqOdd⟩
      rw [hVal, Nat.add_comm, Nat.pow_succ]
      omega
    · have hOdd : (k + 1) % 2 = 1 := by omega
      rw [val2_of_odd _ hOdd, Nat.pow_zero]
      exact ⟨k + 1, by omega, hOdd⟩

theorem syracuse_mul_pow_val2 (n : Nat) :
    syracuse n * 2 ^ (val2 (3 * n + 1)) = 3 * n + 1 := by
  unfold syracuse syrNext
  obtain ⟨q, hq⟩ := pow_val2_dvd (3 * n + 1) (by omega)
  have hPos : 0 < 2 ^ (val2 (3 * n + 1)) := Nat.pow_pos (by decide : 0 < 2)
  have hDiv : (3 * n + 1) / 2 ^ (val2 (3 * n + 1)) = q := by
    rw [hq, Nat.mul_comm]
    exact Nat.mul_div_cancel_left q hPos
  rw [hDiv, hq, Nat.mul_comm]

theorem syracuse_pos (n : Nat) : 1 ≤ syracuse n := by
  have hEq := syracuse_mul_pow_val2 n
  by_contra h0
  have : syracuse n = 0 := by omega
  rw [this, Nat.zero_mul] at hEq
  omega

theorem syracuse_odd (n : Nat) : (syracuse n) % 2 = 1 := by
  obtain ⟨q, hq, hqOdd⟩ := pow_val2_exact_odd (3 * n + 1) (by omega)
  unfold syracuse syrNext
  have hPos : 0 < 2 ^ (val2 (3 * n + 1)) := Nat.pow_pos (by decide : 0 < 2)
  have hDiv : (3 * n + 1) / 2 ^ (val2 (3 * n + 1)) = q := by
    rw [hq, Nat.mul_comm]
    exact Nat.mul_div_cancel_left q hPos
  rw [hDiv]
  exact hqOdd

theorem syracuseIter_pos (k n : Nat) (hn : 1 ≤ n) : 1 ≤ syracuseIter k n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [syracuseIter_succ]
    exact syracuse_pos _

theorem syracuseIter_odd (k n : Nat) (hodd : n % 2 = 1) : (syracuseIter k n) % 2 = 1 := by
  induction k with
  | zero => exact hodd
  | succ k ih =>
    rw [syracuseIter_succ]
    exact syracuse_odd _

theorem val2_four_mul (m : Nat) (hm : 1 ≤ m) : val2 (4 * m) = 2 + val2 m := by
  have h1 : 4 * m = 2 * (2 * m) := by omega
  rw [h1, val2_two_mul _ (by omega), val2_two_mul _ hm]
  omega

theorem val2_eight_mul (m : Nat) (hm : 1 ≤ m) : val2 (8 * m) = 3 + val2 m := by
  have h1 : 8 * m = 2 * (4 * m) := by omega
  rw [h1, val2_two_mul _ (by omega), val2_four_mul _ hm]
  omega

theorem activeWidth_pos (n : Nat) : 1 ≤ activeWidth n := by
  unfold activeWidth
  omega

theorem activeWidth_le_iff (m k : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    activeWidth m ≤ activeWidth k ↔ m < 2 ^ (activeWidth k) := by
  constructor
  · intro h
    have hLt : m < 2 ^ (activeWidth m) := lt_pow_log2_succ_self m
    have hPow : 2 ^ (activeWidth m) ≤ 2 ^ (activeWidth k) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) h
    omega
  · intro h
    have hLow : 2 ^ (Nat.log2 m) ≤ m := pow_log2_le_self m hm
    have hPowLt : 2 ^ (Nat.log2 m) < 2 ^ (activeWidth k) := by omega
    have hExp : Nat.log2 m < activeWidth k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hPowLt
    unfold activeWidth at *
    omega

theorem activeWidth_lt_of_lt_pow (m d : Nat) (hm : 1 ≤ m) (h : m < 2 ^ d) :
    activeWidth m ≤ d := by
  have hLow : 2 ^ (Nat.log2 m) ≤ m := pow_log2_le_self m hm
  have hPowLt : 2 ^ (Nat.log2 m) < 2 ^ d := by omega
  have hExp : Nat.log2 m < d :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hPowLt
  unfold activeWidth
  omega

theorem val2_succ_le_activeWidth (m : Nat) (hm : 1 ≤ m) :
    val2 (m + 1) ≤ activeWidth m := by
  obtain ⟨q, hq⟩ := pow_val2_dvd (m + 1) (by omega)
  have hqPos : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, Nat.mul_zero] at hq
    omega
  have hPowLe : 2 ^ (val2 (m + 1)) ≤ m + 1 := by omega
  have hLt : m < 2 ^ (activeWidth m) := lt_pow_log2_succ_self m
  have hPowLt : 2 ^ (val2 (m + 1)) ≤ 2 ^ (activeWidth m) := by omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hPowLt

/-! ### Section 1: Tesseract Cell Container -/

/--
  Three-constructor inductive TesseractCell:
  1. unit : base (TesseractCell 1)
  2. flux : depth-advancing 3-state carry (d → d+1)
  3. wall : seal marker at MSB boundary (d → d)
-/
inductive TesseractCell : Nat → Type where
  | unit : TesseractCell 1
  | flux {d : Nat} (c : Fin 3) (prev : TesseractCell d) : TesseractCell (d + 1)
  | wall {d : Nat} (bound : d ≥ 1) (reg : TesseractCell d) : TesseractCell d

/-! ### Section 2: Q4 Tesseract Carry Invariance -/

/-- Per-nibble transition: 3*v + c = 16*c' + v' -/
def nibbleStep (v : Fin 16) (c : Fin 3) : (Fin 16) × (Fin 3) :=
  let sum := 3 * v.val + c.val
  (⟨sum % 16, by omega⟩, ⟨sum / 16, by omega⟩)

/-- Theorem 1: Tesseract carry invariance (c' ≤ 2 always) -/
theorem tesseract_carry_invariant (v : Fin 16) (c : Fin 3) :
    (nibbleStep v c).2.val ≤ 2 := by
  cases v <;> cases c <;> decide

/-- 4/3 cascade: 3^3 = 27 < 32 = 2^5 -/
theorem cascade_4_3_numerator_bound :
    3 ^ 3 < 2 ^ 5 := by decide

/-! ### Section 3: Pin-Reset Fuel Injection Congruence -/

/--
  Lemma 2a: Pin-reset exact divisibility.
  If s = val2(3n+1) ≥ 1 and r = val2(T(n)+1) - 1,
  then 2^(s + r + 1) | (3n + 1 + 2^s).
-/
theorem pin_reset_divisibility (n : Nat) (_hn : n > 0) (_hodd : n % 2 = 1) :
    let s := val2 (3 * n + 1)
    let y := syracuse n
    let r := val2 (y + 1) - 1
    2 ^ (s + r + 1) ∣ (3 * n + 1 + 2 ^ s) := by
  dsimp only
  have hy : syracuse n * 2 ^ (val2 (3 * n + 1)) = 3 * n + 1 :=
    syracuse_mul_pow_val2 n
  have hkey : 3 * n + 1 + 2 ^ (val2 (3 * n + 1)) =
      2 ^ (val2 (3 * n + 1)) * (syracuse n + 1) := by
    rw [← hy, Nat.mul_add, Nat.mul_one, Nat.mul_comm (syracuse n), Nat.add_comm]
  have hyPlusPos : 1 ≤ syracuse n + 1 := by omega
  have hrPos : 1 ≤ val2 (syracuse n + 1) := by
    have hOdd := syracuse_odd n
    have hEven : syracuse n + 1 = 2 * ((syracuse n + 1) / 2) := by omega
    rw [hEven, val2_two_mul _ (by omega)]
    omega
  have hr : val2 (syracuse n + 1) - 1 + 1 = val2 (syracuse n + 1) := by omega
  obtain ⟨q, hq⟩ := pow_val2_dvd (syracuse n + 1) hyPlusPos
  refine ⟨q, ?_⟩
  rw [hkey, hq, ← hr, Nat.add_assoc, Nat.pow_add, Nat.mul_assoc]

/--
  Lemma 2b: Width contraction at pin reset.
  If s ≥ r + 3 and L(n) ≥ r + 2, then L(T(n)) ≤ L(n) - 1 - r.
-/
theorem pin_reset_width_drop (n : Nat) (hn : n > 1) (_hodd : n % 2 = 1)
    (s r : Nat)
    (hs : s = val2 (3 * n + 1))
    (_hr : r = val2 (syracuse n + 1) - 1)
    (hsr : s ≥ r + 3)
    (hL : activeWidth n ≥ r + 2) :
    activeWidth (syracuse n) ≤ activeWidth n - 1 - r := by
  have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
  have h3n : 3 * n + 1 < 2 ^ (activeWidth n + 2) := by
    have hPow4 : 2 ^ (activeWidth n + 2) = 4 * 2 ^ (activeWidth n) := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hPos : 1 ≤ 2 ^ (activeWidth n) := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hy := syracuse_mul_pow_val2 n
  rw [← hs] at hy
  have hTargetExp : activeWidth n + 2 = (activeWidth n - 1 - r) + (r + 3) := by omega
  have hPowSplit : 2 ^ (activeWidth n + 2) = 2 ^ (activeWidth n - 1 - r) * 2 ^ (r + 3) := by
    rw [hTargetExp, Nat.pow_add]
  have hPowS : 2 ^ (r + 3) ≤ 2 ^ s :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsr
  have hMulLt : syracuse n * 2 ^ (r + 3) < 2 ^ (activeWidth n - 1 - r) * 2 ^ (r + 3) := by
    calc
      syracuse n * 2 ^ (r + 3) ≤ syracuse n * 2 ^ s :=
        Nat.mul_le_mul_left (syracuse n) hPowS
      _ = 3 * n + 1 := hy
      _ < 2 ^ (activeWidth n + 2) := h3n
      _ = 2 ^ (activeWidth n - 1 - r) * 2 ^ (r + 3) := hPowSplit
  have hPosR3 : 0 < 2 ^ (r + 3) := Nat.pow_pos (by decide : 0 < 2)
  have hT : syracuse n < 2 ^ (activeWidth n - 1 - r) :=
    Nat.lt_of_mul_lt_mul_right hMulLt
  exact activeWidth_lt_of_lt_pow (syracuse n) (activeWidth n - 1 - r) (syracuse_pos n) hT
/-! ### Section 4: Residue Class Descent -/

/-- Case 1: n ≡ 5 (mod 8), s ≥ 3, Ψ drops by ≥ 5 -/
theorem case1_5mod8_descends (n : Nat) (hn : n > 1) (_hodd : n % 2 = 1)
    (hmod : n % 8 = 5) :
    lyapunovPhi (syracuse n) ≤ lyapunovPhi n - 5 := by
  have hs_ge3 : val2 (3 * n + 1) ≥ 3 := by
    have h8 : 3 * n + 1 = 8 * ((3 * n + 1) / 8) := by omega
    rw [h8, val2_eight_mul _ (by omega)]
    omega
  have hLPos : 1 ≤ activeWidth n := activeWidth_pos n
  have hLdrop : activeWidth (syracuse n) ≤ activeWidth n - 1 := by
    apply activeWidth_lt_of_lt_pow (syracuse n) (activeWidth n - 1) (syracuse_pos n)
    have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
    have hPow2 : 2 ^ (activeWidth n) = 2 * 2 ^ (activeWidth n - 1) := by
      have hEq : activeWidth n = (activeWidth n - 1) + 1 := by omega
      rw [hEq, Nat.pow_succ, Nat.mul_comm]
    have hy := syracuse_mul_pow_val2 n
    have h8Le : 8 ≤ 2 ^ (val2 (3 * n + 1)) := by
      have h23 : 8 = 2 ^ 3 := rfl
      rw [h23]
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs_ge3
    have h8Mul : syracuse n * 8 ≤ syracuse n * 2 ^ (val2 (3 * n + 1)) :=
      Nat.mul_le_mul_left (syracuse n) h8Le
    omega
  have hFuel : val2 (syracuse n + 1) - 1 ≤ activeWidth n - 2 := by
    have h := val2_succ_le_activeWidth (syracuse n) (syracuse_pos n)
    omega
  unfold lyapunovPhi
  omega

/-- Case 2: n ≡ 1 (mod 8), s = 2, closes in k ≤ 2 -/
theorem case2_1mod8_descends (n : Nat) (hn : n > 1) (_hodd : n % 2 = 1)
    (hmod : n % 8 = 1) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ lyapunovPhi (syracuseIter k n) < lyapunovPhi n := by
  have hs2 : val2 (3 * n + 1) = 2 := by
    have h4 : 3 * n + 1 = 4 * ((3 * n + 1) / 4) := by omega
    rw [h4, val2_four_mul _ (by omega), val2_of_odd _ (by omega)]
  have hTval : syracuse n = (3 * n + 1) / 4 := by
    unfold syracuse syrNext
    rw [hs2]
    rfl
  have hFuelN : val2 (n + 1) = 1 := by
    have h : n + 1 = 2 * ((n + 1) / 2) := by omega
    rw [h, val2_two_mul _ (by omega), val2_of_odd _ (by omega)]
  have hFuelT : val2 (syracuse n + 1) = 1 := by
    have hPlus : syracuse n + 1 = 2 * (3 * (n / 8) + 1) := by omega
    rw [hPlus, val2_two_mul _ (by omega), val2_of_odd _ (by omega)]
  by_cases hDrop : activeWidth (syracuse n) < activeWidth n
  · refine ⟨1, by omega, by omega, ?_⟩
    simp only [syracuseIter, Nat.repeat]
    unfold lyapunovPhi
    rw [hFuelT, hFuelN]
    omega
  · refine ⟨2, by omega, by omega, ?_⟩
    have hLGe : activeWidth n ≤ activeWidth (syracuse n) := by omega
    have hNoDrop : 2 ^ (activeWidth n - 1) ≤ syracuse n := by
      have hLow := pow_log2_le_self (syracuse n) (syracuse_pos n)
      unfold activeWidth at hLGe
      have hSub : activeWidth n - 1 ≤ Nat.log2 (syracuse n) := by omega
      have hPow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hSub
      omega
    have hPow2 : 2 ^ (activeWidth n) = 2 * 2 ^ (activeWidth n - 1) := by
      have hEq : activeWidth n = (activeWidth n - 1) + 1 := by
        have := activeWidth_pos n; omega
      rw [hEq, Nat.pow_succ, Nat.mul_comm]
    have hNGe : 8 ≤ n := by omega
    have hT15 : syracuse n % 8 = 1 ∨ syracuse n % 8 = 5 := by omega
    have hT2Lt : syracuseIter 2 n < 2 ^ (activeWidth n - 1) := by
      simp only [syracuseIter, Nat.repeat]
      have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
      rcases hT15 with (hT1 | hT5)
      · have hsT : val2 (3 * syracuse n + 1) = 2 := by
          have h4 : 3 * syracuse n + 1 = 4 * ((3 * syracuse n + 1) / 4) := by omega
          rw [h4, val2_four_mul _ (by omega), val2_of_odd _ (by omega)]
        have hT2val : syracuse (syracuse n) = (3 * syracuse n + 1) / 4 := by
          unfold syracuse syrNext
          rw [hsT]
          rfl
        omega
      · have hsT : val2 (3 * syracuse n + 1) ≥ 3 := by
          have h8 : 3 * syracuse n + 1 = 8 * ((3 * syracuse n + 1) / 8) := by omega
          rw [h8, val2_eight_mul _ (by omega)]
          omega
        have hy2 := syracuse_mul_pow_val2 (syracuse n)
        have h8Le : 8 ≤ 2 ^ (val2 (3 * syracuse n + 1)) := by
          have h23 : 8 = 2 ^ 3 := rfl
          rw [h23]
          exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsT
        have h8Mul : syracuse (syracuse n) * 8 ≤
            syracuse (syracuse n) * 2 ^ (val2 (3 * syracuse n + 1)) :=
          Nat.mul_le_mul_left (syracuse (syracuse n)) h8Le
        omega
    have hW2 : activeWidth (syracuseIter 2 n) ≤ activeWidth n - 1 :=
      activeWidth_lt_of_lt_pow (syracuseIter 2 n) (activeWidth n - 1)
        (syracuseIter_pos 2 n (by omega)) hT2Lt
    have hFuelT2 : val2 (syracuseIter 2 n + 1) = 1 := by
      have hOdd2 := syracuseIter_odd 2 n (by omega)
      have hEven : syracuseIter 2 n + 1 = 2 * ((syracuseIter 2 n + 1) / 2) := by omega
      rw [hEven, val2_two_mul _ (by omega), val2_of_odd _ (by omega)]
    unfold lyapunovPhi
    rw [hFuelT2, hFuelN]
    have := activeWidth_pos n
    omega

/-- Helper: one step from n ≡ 3 (mod 8) gives T(n) = (3n + 1)/2 and Ψ(T(n)) ≤ Ψ(n) + 3 -/
theorem step_3mod8_bound (n : Nat) (hn : n > 1) (hmod : n % 8 = 3) :
    syracuse n = (3 * n + 1) / 2 ∧ lyapunovPhi (syracuse n) ≤ lyapunovPhi n + 3 := by
  have hs1 : val2 (3 * n + 1) = 1 := by
    have h2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    rw [h2, val2_two_mul _ (by omega), val2_of_odd _ (by omega)]
  have hTval : syracuse n = (3 * n + 1) / 2 := by
    unfold syracuse syrNext
    rw [hs1, Nat.pow_one]
  refine ⟨hTval, ?_⟩
  have hFuelN : val2 (n + 1) = 2 := by
    have h : n + 1 = 4 * ((n + 1) / 4) := by omega
    rw [h, val2_four_mul _ (by omega), val2_of_odd _ (by omega)]
    omega
  have hFuelT : val2 (syracuse n + 1) = 1 := by
    have hPlus : syracuse n + 1 = 2 * ((syracuse n + 1) / 2) := by omega
    rw [hPlus, val2_two_mul _ (by omega), val2_of_odd _ (by omega)]
  have hW : activeWidth (syracuse n) ≤ activeWidth n + 1 := by
    apply activeWidth_lt_of_lt_pow (syracuse n) (activeWidth n + 1) (syracuse_pos n)
    have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
    have hPow2 : 2 ^ (activeWidth n + 1) = 2 * 2 ^ (activeWidth n) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  unfold lyapunovPhi
  rw [hFuelN, hFuelT]
  omega

/-- Case 3a: n ≡ 3 (mod 8), m even → T(n) ≡ 5, k = 2 -/
theorem case3a_3mod8_m_even (n : Nat) (hn : n > 1) (_hodd : n % 2 = 1)
    (hmod : n % 8 = 3) (hEven : (n / 8) % 2 = 0) :
    lyapunovPhi (syracuseIter 2 n) ≤ lyapunovPhi n - 2 := by
  obtain ⟨hTval, hStep1⟩ := step_3mod8_bound n hn hmod
  have hT5 : syracuse n % 8 = 5 := by omega
  have hStep2 : lyapunovPhi (syracuseIter 2 n) ≤ lyapunovPhi (syracuse n) - 5 := by
    simp only [syracuseIter, Nat.repeat]
    exact case1_5mod8_descends (syracuse n) (by omega) (syracuse_odd n) hT5
  omega

/-- Case 3b: n ≡ 3 (mod 8), m odd → T(n) ≡ 1, k ≤ 3 -/
theorem case3b_3mod8_m_odd (n : Nat) (hn : n > 1) (_hodd : n % 2 = 1)
    (hmod : n % 8 = 3) (hOdd : (n / 8) % 2 = 1) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ lyapunovPhi (syracuseIter k n) < lyapunovPhi n := by
  obtain ⟨hTval, hStep1⟩ := step_3mod8_bound n hn hmod
  have hT1 : syracuse n % 8 = 1 := by omega
  obtain ⟨k2, hk21, hk22, hdrop⟩ :=
    case2_1mod8_descends (syracuse n) (by omega) (syracuse_odd n) hT1
  refine ⟨k2 + 1, by omega, by omega, ?_⟩
  rw [syracuseIter_add, syracuseIter_succ, syracuseIter_zero]
  omega

/-- Combined local descent for all non-7 (mod 8) residue classes in k ≤ 3 steps -/
theorem non_7mod8_local_descent (n : Nat) (hn : n > 1) (hodd : n % 2 = 1)
    (hNot7 : n % 8 ≠ 7) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ lyapunovPhi (syracuseIter k n) < lyapunovPhi n := by
  have hMod : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 := by omega
  rcases hMod with (h1 | h3 | h5)
  · obtain ⟨k, hk1, hk2, hdrop⟩ := case2_1mod8_descends n hn hodd h1
    exact ⟨k, hk1, by omega, hdrop⟩
  · by_cases hEven : (n / 8) % 2 = 0
    · refine ⟨2, by omega, by omega, ?_⟩
      have hD := case3a_3mod8_m_even n hn hodd h3 hEven
      have hPhiGe : 5 ≤ lyapunovPhi n := by
        unfold lyapunovPhi
        have := activeWidth_pos n
        omega
      omega
    · exact case3b_3mod8_m_odd n hn hodd h3 (by omega)
  · refine ⟨1, by omega, by omega, ?_⟩
    simp only [syracuseIter, Nat.repeat]
    have hD := case1_5mod8_descends n hn hodd h5
    have hPhiGe : 5 ≤ lyapunovPhi n := by
      unfold lyapunovPhi
      have := activeWidth_pos n
      omega
    omega

end ZeroRegimentHypercube
