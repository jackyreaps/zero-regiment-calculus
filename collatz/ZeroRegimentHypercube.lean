/-
  collatz/ZeroRegimentHypercube.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Infinite Hypercube Tower, Q4 Tesseract Carry Invariance,
  Pin-Reset Fuel Injection, and Residue Class Bounds.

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
  | zero =>
    rw [Nat.zero_add, syracuseIter_zero]
  | succ a ih =>
    rw [Nat.succ_add, syracuseIter_succ, ih, syracuseIter_succ]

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
        calc
          val2 (k + 1) = val2 (2 * ((k + 1) / 2)) := by rw [← hEq]
          _ = 1 + val2 ((k + 1) / 2) := val2_two_mul _ hPos
      obtain ⟨q, hq⟩ := ih ((k + 1) / 2) (by omega) hPos
      generalize hv : val2 ((k + 1) / 2) = v at hVal hq
      refine ⟨q, ?_⟩
      calc
        k + 1 = 2 * ((k + 1) / 2) := hEq
        _ = 2 * (2 ^ v * q) := by rw [hq]
        _ = (2 * 2 ^ v) * q := (Nat.mul_assoc 2 (2 ^ v) q).symm
        _ = (2 ^ v * 2) * q := by rw [Nat.mul_comm 2 (2 ^ v)]
        _ = 2 ^ (v + 1) * q := by rw [← Nat.pow_succ]
        _ = 2 ^ (val2 (k + 1)) * q := by rw [hVal, Nat.add_comm]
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
        calc
          val2 (k + 1) = val2 (2 * ((k + 1) / 2)) := by rw [← hEq]
          _ = 1 + val2 ((k + 1) / 2) := val2_two_mul _ hPos
      obtain ⟨q, hq, hqOdd⟩ := ih ((k + 1) / 2) (by omega) hPos
      generalize hv : val2 ((k + 1) / 2) = v at hVal hq
      refine ⟨q, ?_, hqOdd⟩
      calc
        k + 1 = 2 * ((k + 1) / 2) := hEq
        _ = 2 * (2 ^ v * q) := by rw [hq]
        _ = (2 * 2 ^ v) * q := (Nat.mul_assoc 2 (2 ^ v) q).symm
        _ = (2 ^ v * 2) * q := by rw [Nat.mul_comm 2 (2 ^ v)]
        _ = 2 ^ (v + 1) * q := by rw [← Nat.pow_succ]
        _ = 2 ^ (val2 (k + 1)) * q := by rw [hVal, Nat.add_comm]
    · have hOdd : (k + 1) % 2 = 1 := by omega
      rw [val2_of_odd _ hOdd, Nat.pow_zero]
      exact ⟨k + 1, by omega, hOdd⟩

theorem syracuse_mul_pow_val2 (n : Nat) :
    syracuse n * 2 ^ (val2 (3 * n + 1)) = 3 * n + 1 := by
  unfold syracuse syrNext
  have hmPos : 1 ≤ 3 * n + 1 := by omega
  generalize hm : 3 * n + 1 = m at hmPos ⊢
  obtain ⟨q, hq⟩ := pow_val2_dvd m hmPos
  generalize hv : val2 m = v at hq
  have hPos : 0 < 2 ^ v := Nat.pow_pos (by decide : 0 < 2)
  have hDiv : m / 2 ^ v = q := by
    rw [hq]
    exact Nat.mul_div_cancel_left q hPos
  rw [hDiv, hq, Nat.mul_comm]

theorem syracuse_pos (n : Nat) : 1 ≤ syracuse n := by
  have hEq := syracuse_mul_pow_val2 n
  cases h : syracuse n with
  | zero =>
    rw [h, Nat.zero_mul] at hEq
    omega
  | succ _ => omega

theorem syracuse_odd (n : Nat) : (syracuse n) % 2 = 1 := by
  unfold syracuse syrNext
  have hmPos : 1 ≤ 3 * n + 1 := by omega
  generalize hm : 3 * n + 1 = m at hmPos ⊢
  obtain ⟨q, hq, hqOdd⟩ := pow_val2_exact_odd m hmPos
  generalize hv : val2 m = v at hq
  have hPos : 0 < 2 ^ v := Nat.pow_pos (by decide : 0 < 2)
  have hDiv : m / 2 ^ v = q := by
    rw [hq]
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

theorem activeWidth_lt_of_lt_pow (m d : Nat) (hm : 1 ≤ m) (h : m < 2 ^ d) :
    activeWidth m ≤ d := by
  have hLow : 2 ^ (Nat.log2 m) ≤ m := pow_log2_le_self m hm
  have hPowLt : 2 ^ (Nat.log2 m) < 2 ^ d := by omega
  have hExp : Nat.log2 m < d :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hPowLt
  unfold activeWidth
  omega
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
  have hv := v.isLt
  have hc := c.isLt
  unfold nibbleStep
  dsimp only
  omega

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
    have hMulComm : syracuse n * 2 ^ (val2 (3 * n + 1)) =
        2 ^ (val2 (3 * n + 1)) * syracuse n := Nat.mul_comm _ _
    have hDist : 2 ^ (val2 (3 * n + 1)) * (syracuse n + 1) =
        2 ^ (val2 (3 * n + 1)) * syracuse n + 2 ^ (val2 (3 * n + 1)) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hyPlusPos : 1 ≤ syracuse n + 1 := by omega
  have hrPos : 1 ≤ val2 (syracuse n + 1) := by
    have hOdd := syracuse_odd n
    have hEven : syracuse n + 1 = 2 * ((syracuse n + 1) / 2) := by omega
    rw [hEven, val2_two_mul _ (by omega)]
    omega
  have hr : val2 (syracuse n + 1) - 1 + 1 = val2 (syracuse n + 1) := by omega
  obtain ⟨q, hq⟩ := pow_val2_dvd (syracuse n + 1) hyPlusPos
  refine ⟨q, ?_⟩
  have hPowEq : 2 ^ (val2 (3 * n + 1) + (val2 (syracuse n + 1) - 1) + 1) * q =
      2 ^ (val2 (3 * n + 1)) * (2 ^ (val2 (syracuse n + 1)) * q) := by
    rw [Nat.add_assoc, Nat.pow_add, Nat.mul_assoc, hr]
  rw [hkey, hPowEq, ← hq]

/--
  Lemma 2b: Width contraction at pin reset.
  If s ≥ r + 3 and L(n) ≥ r + 2, then L(T(n)) ≤ L(n) - 1 - r.
-/
theorem pin_reset_width_drop (n : Nat) (_hn : n > 1) (_hodd : n % 2 = 1)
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
  have hT : syracuse n < 2 ^ (activeWidth n - 1 - r) :=
    Nat.lt_of_mul_lt_mul_right hMulLt
  exact activeWidth_lt_of_lt_pow (syracuse n) (activeWidth n - 1 - r) (syracuse_pos n) hT
/-! ### Section 4: Residue Class Bit-Width Bounds -/

/-- Helper: 2 ^ activeWidth n = 2 * 2 ^ (activeWidth n - 1) -/
theorem two_pow_activeWidth_eq (n : Nat) :
    2 ^ (activeWidth n) = 2 * 2 ^ (activeWidth n - 1) := by
  have hPos : 1 ≤ activeWidth n := activeWidth_pos n
  generalize hk : activeWidth n - 1 = k
  have hEq : activeWidth n = k + 1 := by omega
  rw [hEq, Nat.pow_succ, Nat.mul_comm]

/-- Case 1: n ≡ 5 (mod 8), s ≥ 3, active bit-width drops by ≥ 1 in 1 step -/
theorem case1_5mod8_width_drop (n : Nat) (_hn : n > 1) (_hodd : n % 2 = 1)
    (hmod : n % 8 = 5) :
    activeWidth (syracuse n) ≤ activeWidth n - 1 := by
  have hs_ge3 : val2 (3 * n + 1) ≥ 3 := by
    have h8 : 3 * n + 1 = 8 * ((3 * n + 1) / 8) := by omega
    rw [h8, val2_eight_mul _ (by omega)]
    omega
  apply activeWidth_lt_of_lt_pow (syracuse n) (activeWidth n - 1) (syracuse_pos n)
  have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
  have hPow2 := two_pow_activeWidth_eq n
  have hy := syracuse_mul_pow_val2 n
  have h8Le : 8 ≤ 2 ^ (val2 (3 * n + 1)) := by
    have h23 : 8 = 2 ^ 3 := rfl
    rw [h23]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs_ge3
  have h8Mul : syracuse n * 8 ≤ syracuse n * 2 ^ (val2 (3 * n + 1)) :=
    Nat.mul_le_mul_left (syracuse n) h8Le
  omega

/-- Case 2: n ≡ 1 (mod 8), s = 2, strict numerical contraction T(n) < n and L(T(n)) ≤ L(n) -/
theorem case2_1mod8_contraction (n : Nat) (hn : n > 1) (_hodd : n % 2 = 1)
    (hmod : n % 8 = 1) :
    syracuse n < n ∧ activeWidth (syracuse n) ≤ activeWidth n := by
  have hs2 : val2 (3 * n + 1) = 2 := by
    have h4 : 3 * n + 1 = 4 * ((3 * n + 1) / 4) := by omega
    rw [h4, val2_four_mul _ (by omega), val2_of_odd _ (by omega)]
  have hTval : syracuse n = (3 * n + 1) / 4 := by
    change (3 * n + 1) / 2 ^ (val2 (3 * n + 1)) = (3 * n + 1) / 4
    rw [hs2]
  refine ⟨by omega, ?_⟩
  apply activeWidth_lt_of_lt_pow (syracuse n) (activeWidth n) (syracuse_pos n)
  have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
  omega

/-- Helper: one step from n ≡ 3 (mod 8) gives T(n) = (3n + 1)/2 -/
theorem step_3mod8_val (n : Nat) (_hn : n > 1) (hmod : n % 8 = 3) :
    syracuse n = (3 * n + 1) / 2 := by
  have hs1 : val2 (3 * n + 1) = 1 := by
    have h2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    rw [h2, val2_two_mul _ (by omega), val2_of_odd _ (by omega)]
  change (3 * n + 1) / 2 ^ (val2 (3 * n + 1)) = (3 * n + 1) / 2
  rw [hs1, Nat.pow_one]

/-- Case 3a: n ≡ 3 (mod 8), m even → T(n) ≡ 5 (mod 8), strict numerical contraction T²(n) < n and L(T²(n)) ≤ L(n) -/
theorem case3a_3mod8_m_even (n : Nat) (hn : n > 1) (_hodd : n % 2 = 1)
    (hmod : n % 8 = 3) (hEven : (n / 8) % 2 = 0) :
    syracuseIter 2 n < n ∧ activeWidth (syracuseIter 2 n) ≤ activeWidth n := by
  have hTval := step_3mod8_val n hn hmod
  have hT5 : syracuse n % 8 = 5 := by omega
  have hsT : val2 (3 * syracuse n + 1) ≥ 3 := by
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
  have hBound2 : syracuse (syracuse n) * 8 ≤ 3 * syracuse n + 1 :=
    Nat.le_trans h8Mul (Nat.le_of_eq hy2)
  have hStep2Eq : syracuseIter 2 n = syracuse (syracuse n) := by
    rw [syracuseIter_succ, syracuseIter_succ, syracuseIter_zero]
  have hNumLt : syracuseIter 2 n < n := by omega
  refine ⟨hNumLt, ?_⟩
  apply activeWidth_lt_of_lt_pow (syracuseIter 2 n) (activeWidth n)
    (syracuseIter_pos 2 n (by omega))
  have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
  omega

/-- Case 3b: n ≡ 3 (mod 8), m odd → T(n) ≡ 1 (mod 8), 2-step glide L(T²(n)) ≤ L(n) + 1 -/
theorem case3b_3mod8_m_odd (n : Nat) (hn : n > 1) (_hodd : n % 2 = 1)
    (hmod : n % 8 = 3) (hOdd : (n / 8) % 2 = 1) :
    activeWidth (syracuseIter 2 n) ≤ activeWidth n + 1 := by
  have hTval := step_3mod8_val n hn hmod
  have hT1 : syracuse n % 8 = 1 := by omega
  have hsT : val2 (3 * syracuse n + 1) = 2 := by
    have h4 : 3 * syracuse n + 1 = 4 * ((3 * syracuse n + 1) / 4) := by omega
    rw [h4, val2_four_mul _ (by omega), val2_of_odd _ (by omega)]
  have hT2val : syracuse (syracuse n) = (3 * syracuse n + 1) / 4 := by
    change (3 * syracuse n + 1) / 2 ^ (val2 (3 * syracuse n + 1)) = (3 * syracuse n + 1) / 4
    rw [hsT]
  apply activeWidth_lt_of_lt_pow (syracuseIter 2 n) (activeWidth n + 1)
    (syracuseIter_pos 2 n (by omega))
  rw [syracuseIter_succ, syracuseIter_succ, syracuseIter_zero]
  have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
  have hPow2 : 2 ^ (activeWidth n + 1) = 2 * 2 ^ (activeWidth n) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- Universal single-step width growth bound across all odd integers: L(T(n)) ≤ L(n) + 1 -/
theorem syracuse_activeWidth_le_succ (n : Nat) (_hn : 1 ≤ n) (hodd : n % 2 = 1) :
    activeWidth (syracuse n) ≤ activeWidth n + 1 := by
  apply activeWidth_lt_of_lt_pow (syracuse n) (activeWidth n + 1) (syracuse_pos n)
  have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
  have hPow2 : 2 ^ (activeWidth n + 1) = 2 * 2 ^ (activeWidth n) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hy := syracuse_mul_pow_val2 n
  have hs1 : 1 ≤ val2 (3 * n + 1) := by
    have hEven : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
    rw [hEven, val2_two_mul _ (by omega)]
    omega
  have h2Le : 2 ≤ 2 ^ (val2 (3 * n + 1)) := by
    have h21 : 2 = 2 ^ 1 := rfl
    rw [h21]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs1
  have h2Mul : syracuse n * 2 ≤ syracuse n * 2 ^ (val2 (3 * n + 1)) :=
    Nat.mul_le_mul_left (syracuse n) h2Le
  have hBound : syracuse n * 2 ≤ 3 * n + 1 :=
    Nat.le_trans h2Mul (Nat.le_of_eq hy)
  have hPos2L : 1 ≤ 2 ^ (activeWidth n) := Nat.pow_pos (by decide : 0 < 2)
  omega

end ZeroRegimentHypercube

