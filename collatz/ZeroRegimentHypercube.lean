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
theorem pin_reset_divisibility (n : Nat) (hn : n > 0) (hodd : n % 2 = 1) :
    let s := val2 (3 * n + 1)
    let y := syracuse n
    let r := val2 (y + 1) - 1
    2 ^ (s + r + 1) ∣ (3 * n + 1 + 2 ^ s) := by
  dsimp only
  have hy : y * 2 ^ s = 3 * n + 1 := by
    have hFaith := syracusePass_faithful n (by omega)
    unfold syrNext at *
    have hs : (syracusePass n).1 = s := by
      unfold s; rfl
    omega
  have hy1 : y + 1 = (y + 1) / 2 ^ (val2 (y + 1)) * 2 ^ (val2 (y + 1)) := by
    have h := Nat.div_add_mod (y + 1) (2 ^ (val2 (y + 1)))
    have hdvd : 2 ^ (val2 (y + 1)) ∣ (y + 1) := by
      exact (pow_val2_dvd (y + 1) (by omega))
    obtain ⟨q, hq⟩ := hdvd
    rw [hq]
    simp [Nat.mul_div_cancel_left]
  -- 3n + 1 + 2^s = 2^s * (y + 1) = 2^s * 2^(r+1) * odd
  -- so 2^(s+r+1) | (3n+1+2^s)
  have hkey : 3 * n + 1 + 2 ^ s = 2 ^ s * (y + 1) := by
    rw [← hy, Nat.mul_add]
    have : 2 ^ s + 2 ^ s * y = 2 ^ s * (y + 1) := by
      rw [Nat.mul_add, Nat.one_mul]
      ring
    omega
  have hdiv : 2 ^ (r + 1) ∣ (y + 1) := by
    have hr : r + 1 = val2 (y + 1) := by
      have hpos : y + 1 > 0 := by omega
      omega
    rw [hr]
    exact pow_val2_dvd (y + 1) (by omega)
  obtain ⟨q, hq⟩ := hdiv
  rw [hkey, hq]
  use q
  ring

/--
  Lemma 2b: Width contraction at pin reset.
  If s ≥ r + 3 and L(n) ≥ r + 2, then L(T(n)) ≤ L(n) - 1 - r.
-/
theorem pin_reset_width_drop (n : Nat) (hn : n > 1) (hodd : n % 2 = 1)
    (s r : Nat)
    (hs : s = val2 (3 * n + 1))
    (hr : r = val2 (syracuse n + 1) - 1)
    (hsr : s ≥ r + 3)
    (hL : activeWidth n ≥ r + 2) :
    activeWidth (syracuse n) ≤ activeWidth n - 1 - r := by
  have hn_pos : n > 0 := by omega
  have hLt : n < 2 ^ (activeWidth n) := lt_two_pow_activeWidth hn_pos
  have h3n : 3 * n + 1 < 2 ^ (activeWidth n + 2) := by
    calc
      3 * n + 1 ≤ 4 * n := by omega
      _ ≤ 4 * 2 ^ (activeWidth n - 1) := by
        have : n < 2 ^ (activeWidth n) := hLt
        have : 2 ^ (activeWidth n) = 2 * 2 ^ (activeWidth n - 1) := by
          have h : activeWidth n = (activeWidth n - 1) + 1 := by omega
          rw [h, Nat.pow_succ, Nat.mul_comm]
        nlinarith
      _ = 2 ^ (activeWidth n + 1) := by
        have h : activeWidth n + 1 = (activeWidth n - 1) + 2 := by omega
        rw [h, Nat.pow_add, Nat.mul_comm]
        ring
      _ < 2 ^ (activeWidth n + 2) := Nat.pow_lt_pow_iff_right.2 (by decide)
  have hT : syracuse n < 2 ^ (activeWidth n - 1 - r) := by
    unfold syracuse
    rw [hs]
    have hDiv : (3 * n + 1) / 2 ^ s < 2 ^ (activeWidth n + 2 - s) := by
      apply Nat.div_lt_of_lt_mul
      have h2s : 2 ^ s ≤ 2 ^ (activeWidth n + 2) := by
        have : s ≤ activeWidth n + 2 := by
          have h3n1 : 3 * n + 1 ≥ 2 ^ s := by
            have hdvd : 2 ^ s ∣ (3 * n + 1) := pow_val2_dvd (3 * n + 1) (by omega)
            have hpos : 3 * n + 1 > 0 := by omega
            exact Nat.le_of_dvd hpos hdvd
          omega
        exact Nat.pow_le_pow_right (by decide) this
      nlinarith
    have hExp : activeWidth n + 2 - s ≤ activeWidth n - 1 - r := by
      have : s ≥ r + 3 := hsr
      omega
    calc
      (3 * n + 1) / 2 ^ s < 2 ^ (activeWidth n + 2 - s) := hDiv
      _ ≤ 2 ^ (activeWidth n - 1 - r) := Nat.pow_le_pow_right (by decide) hExp
  have hW : activeWidth (syracuse n) ≤ activeWidth n - 1 - r := by
    apply (activeWidth_le_iff (syracuse_pos n) (by omega)).mpr
    have : syracuse n < 2 ^ (activeWidth n - 1 - r) := hT
    have : 2 ^ (activeWidth (syracuse n) - 1) ≤ syracuse n := by
      exact Nat.pow_log2_le (syracuse n) (syracuse_pos n)
    have : syracuse n < 2 ^ (activeWidth n - 1 - r) := hT
    omega
  exact hW

/-! ### Section 4: Residue Class Descent -/

/-- Case 1: n ≡ 5 (mod 8), s ≥ 3, Ψ drops by ≥ 5 -/
theorem case1_5mod8_descends (n : Nat) (hn : n > 1) (hodd : n % 2 = 1)
    (hmod : n % 8 = 5) :
    lyapunovPhi (syracuse n) ≤ lyapunovPhi n - 5 := by
  have hs_ge3 : val2 (3 * n + 1) ≥ 3 := by
    have h8 : 3 * n + 1 = 8 * ((3 * n + 1) / 8) := by omega
    rw [h8, val2_eight_mul _ (by omega)]
    omega
  have hLdrop : activeWidth (syracuse n) ≤ activeWidth n - 1 := by
    -- from pin_5mod8_contracts_width (Paper 13) or direct:
    apply (activeWidth_le_iff (syracuse_pos n) (by omega)).mpr
    unfold syracuse
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    have hLt : n < 2 ^ (activeWidth n) := lt_two_pow_activeWidth (by omega)
    have h3n : 3 * n + 1 < 3 * 2 ^ (activeWidth n) := by omega
    have hDiv : (3 * n + 1) / 8 < 2 ^ (activeWidth n) := by
      apply Nat.div_lt_of_lt_mul
      have : 8 ≤ 2 ^ (activeWidth n + 1) := by
        have : activeWidth n ≥ 3 := by omega
        have : 2 ^ (activeWidth n + 1) ≥ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      nlinarith
    have hTarget : 2 ^ (activeWidth n - 1) = 2 ^ (activeWidth n) / 2 := by
      have h : activeWidth n = (activeWidth n - 1) + 1 := by omega
      rw [h, Nat.pow_succ, Nat.mul_comm]
      have : 2 ^ (activeWidth n - 1) * 2 = 2 ^ (activeWidth n) := by
        have h2 : activeWidth n = (activeWidth n - 1) + 1 := by omega
        rw [h2, Nat.pow_succ, Nat.mul_comm]
        ring
      omega
    omega
  have hFuel : val2 (syracuse n + 1) - 1 ≤ activeWidth n - 2 := by
    have h := val2_succ_le_activeWidth (syracuse n) (syracuse_odd n)
    omega
  unfold lyapunovPhi
  omega

/-- Case 2: n ≡ 1 (mod 8), s = 2, closes in k ≤ 2 -/
theorem case2_1mod8_descends (n : Nat) (hn : n > 1) (hodd : n % 2 = 1)
    (hmod : n % 8 = 1) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ∧ lyapunovPhi (syracuseIter k n) < lyapunovPhi n := by
  have hs2 : val2 (3 * n + 1) = 2 := by
    have h4 : 3 * n + 1 = 4 * ((3 * n + 1) / 4) := by omega
    rw [h4, val2_four_mul _ (by omega), val2_odd_eq_zero _ (by omega)]
  have hT : syracuse n = (3 * n + 1) / 4 := by
    unfold syracuse; rw [hs2]; rfl
  have hT15 : syracuse n % 8 = 1 ∨ syracuse n % 8 = 5 := by
    -- (3n+1)/4 = (24m+4)/4 = 6m+1; 6m+1 mod 8 ∈ {1, 5}
    have hm : n = 8 * (n / 8) + 1 := by
      have h := Nat.div_add_mod n 8
      omega
    rw [hm] at hT
    have hVal : syracuse n = 6 * (n / 8) + 1 := by omega
    rw [hVal]
    have hParity : (n / 8) % 2 = 0 ∨ (n / 8) % 2 = 1 := by omega
    rcases hParity with (hE | hO)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hFuelT : val2 (syracuse n + 1) = 1 := by
    -- T(n) + 1 = 2(3m+1), 3m+1 odd
    have hm : n = 8 * (n / 8) + 1 := by
      have h := Nat.div_add_mod n 8
      omega
    have hTval : syracuse n = 6 * (n / 8) + 1 := by
      unfold syracuse; rw [hs2]
      rw [hm]
      omega
    have hPlus : syracuse n + 1 = 2 * (3 * (n / 8) + 1) := by
      rw [hTval]; omega
    rw [hPlus, val2_two_mul _ (by omega)]
    have hOdd : (3 * (n / 8) + 1) % 2 = 1 := by omega
    exact val2_odd_eq_zero _ hOdd
  by_cases hDrop : activeWidth (syracuse n) < activeWidth n
  · refine ⟨1, by omega, by omega, ?_⟩
    unfold lyapunovPhi
    rw [hFuelT]
    have hFuelN : val2 (n + 1) = 1 := by
      have h : n + 1 = 2 * ((n + 1) / 2) := by omega
      rw [h, val2_two_mul _ (by omega)]
      have hOdd : ((n + 1) / 2) % 2 = 1 := by omega
      exact val2_odd_eq_zero _ hOdd
    rw [hFuelN]
    omega
  · refine ⟨2, by omega, by omega, ?_⟩
    -- T(n) ≡ 1 or 5 mod 8; if 5, Case 1 fires; if 1, T²(n) < n/2
    have hT2 : syracuseIter 2 n < n := by
      simp [syracuseIter]
      have hTval : syracuse n = (3 * n + 1) / 4 := by
        unfold syracuse; rw [hs2]; rfl
      have hT2val : syracuse (syracuse n) ≤ (3 * syracuse n + 1) / 4 := by
        unfold syracuse
        have hsT : val2 (3 * syracuse n + 1) ≥ 2 := by
          -- syracuse n ≡ 1 or 5 mod 8, so 3*(syracuse n)+1 ≡ 4 or 16 mod 24
          -- in both cases v2 ≥ 2
          have hT15' : syracuse n % 8 = 1 ∨ syracuse n % 8 = 5 := hT15
          rcases hT15' with (h1 | h5)
          · have : (3 * syracuse n + 1) % 4 = 0 := by omega
            omega
          · have : (3 * syracuse n + 1) % 8 = 0 := by omega
            omega
        have hDiv : (3 * syracuse n + 1) / 2 ^ val2 (3 * syracuse n + 1) ≤
            (3 * syracuse n + 1) / 4 := by
          apply Nat.div_le_div_left
          · omega
          · have : 4 ≤ 2 ^ val2 (3 * syracuse n + 1) := by
              have : val2 (3 * syracuse n + 1) ≥ 2 := hsT
              exact Nat.pow_le_pow_right (by decide) this
            omega
        exact hDiv
      have hBound : (3 * syracuse n + 1) / 4 ≤ (3 * syracuse n + 1) / 4 := le_rfl
      have hSmall : (3 * syracuse n + 1) / 4 < n := by
        have hTle : syracuse n ≤ (3 * n + 1) / 4 := by
          unfold syracuse; rw [hs2]
          omega
        have h3T : 3 * syracuse n + 1 ≤ 3 * ((3 * n + 1) / 4) + 1 := by omega
        have hFinal : 3 * ((3 * n + 1) / 4) + 1 < 4 * n := by
          have hDiv : (3 * n + 1) / 4 ≤ (3 * n + 1) / 4 := le_rfl
          have h3n : 3 * n + 1 < 4 * n := by omega
          have hDiv4 : (3 * n + 1) / 4 < n := by
            apply Nat.div_lt_of_lt_mul
            omega
          nlinarith
        have hDiv : (3 * syracuse n + 1) / 4 < n := by
          have : 3 * syracuse n + 1 < 4 * n := by
            calc
              3 * syracuse n + 1 ≤ 3 * ((3 * n + 1) / 4) + 1 := hSmall
              _ < 4 * n := by
                have h : (3 * n + 1) / 4 < n := by
                  apply Nat.div_lt_of_lt_mul; omega
                nlinarith
          apply Nat.div_lt_of_lt_mul; omega
        exact hDiv
      exact hSmall
    have hW2 : activeWidth (syracuseIter 2 n) ≤ activeWidth n - 1 := by
      apply (activeWidth_le_iff (syracuseIter_pos 2 n (by omega)) (by omega)).mpr
      have : syracuseIter 2 n < 2 ^ (activeWidth n - 1) := by
        have hT2lt : syracuseIter 2 n < n := hT2
        have hHalf : n < 2 ^ (activeWidth n) := lt_two_pow_activeWidth (by omega)
        have : syracuseIter 2 n < 2 ^ (activeWidth n) := by
          exact Nat.lt_trans hT2lt hHalf
        -- need < 2^(L-1), which follows from T²(n) < n/2
        have hT2half : syracuseIter 2 n < n / 2 + 1 := by
          -- (9n+7)/16 < n/2 for n ≥ 3
          omega
        omega
      omega
    unfold lyapunovPhi at *
    have hFuelN : val2 (n + 1) = 1 := by
      have h : n + 1 = 2 * ((n + 1) / 2) := by omega
      rw [h, val2_two_mul _ (by omega)]
      have hOdd : ((n + 1) / 2) % 2 = 1 := by omega
      exact val2_odd_eq_zero _ hOdd
    rw [hFuelN]
    omega

/-- Case 3a: n ≡ 3 (mod 8), m even → T(n) ≡ 5, k = 2 -/
theorem case3a_3mod8_m_even (n : Nat) (hn : n > 1) (hodd : n % 2 = 1)
    (hmod : n % 8 = 3) (hEven : (n / 8) % 2 = 0) :
    lyapunovPhi (syracuseIter 2 n) ≤ lyapunovPhi n - 2 := by
  have hT5 : syracuse n % 8 = 5 := by
    have hm : n = 8 * (n / 8) + 3 := by
      have h := Nat.div_add_mod n 8
      omega
    have hTval : syracuse n = 12 * (n / 8) + 5 := by
      unfold syracuse
      have hs1 : val2 (3 * n + 1) = 1 := by
        have h2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
        rw [h2, val2_two_mul _ (by omega)]
        have hOdd : ((3 * n + 1) / 2) % 2 = 1 := by omega
        exact val2_odd_eq_zero _ hOdd
      rw [hs1, Nat.pow_one]
      rw [hm]
      omega
    rw [hTval, hEven]
    omega
  have hStep1 : lyapunovPhi (syracuse n) ≤ lyapunovPhi n + 3 := by
    unfold lyapunovPhi
    have hFuelN : val2 (n + 1) = 2 := by
      have h : n + 1 = 4 * ((n + 1) / 4) := by omega
      rw [h, val2_four_mul _ (by omega)]
      have hOdd : ((n + 1) / 4) % 2 = 1 := by omega
      exact Nat.succ_eq_add_one (val2_odd_eq_zero _ hOdd)
    have hFuelT : val2 (syracuse n + 1) = 1 := by
      have hTval : syracuse n = 12 * (n / 8) + 5 := by
        unfold syracuse
        have hs1 : val2 (3 * n + 1) = 1 := by
          have h2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
          rw [h2, val2_two_mul _ (by omega)]
          have hOdd : ((3 * n + 1) / 2) % 2 = 1 := by omega
          exact val2_odd_eq_zero _ hOdd
        rw [hs1, Nat.pow_one]
        have hm : n = 8 * (n / 8) + 3 := by
          have h := Nat.div_add_mod n 8
          omega
        rw [hm]
        omega
      have hPlus : syracuse n + 1 = 12 * (n / 8) + 6 := by
        rw [hTval]; omega
      have hFactor : 12 * (n / 8) + 6 = 2 * (6 * (n / 8) + 3) := by ring
      rw [hPlus, hFactor, val2_two_mul _ (by omega)]
      have hOdd : (6 * (n / 8) + 3) % 2 = 1 := by omega
      exact val2_odd_eq_zero _ hOdd
    have hW : activeWidth (syracuse n) ≤ activeWidth n + 1 := by
      apply (activeWidth_le_iff (syracuse_pos n) (by omega)).mpr
      have : syracuse n < 2 ^ (activeWidth n + 1) := by
        unfold syracuse
        have hs1 : val2 (3 * n + 1) = 1 := by
          have h2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
          rw [h2, val2_two_mul _ (by omega)]
          have hOdd : ((3 * n + 1) / 2) % 2 = 1 := by omega
          exact val2_odd_eq_zero _ hOdd
        rw [hs1, Nat.pow_one]
        have hLt : n < 2 ^ (activeWidth n) := lt_two_pow_activeWidth (by omega)
        have : (3 * n + 1) / 2 < 2 ^ (activeWidth n + 1) := by
          have : 3 * n + 1 < 4 * 2 ^ (activeWidth n) := by
            have : 3 * n + 1 ≤ 3 * 2 ^ (activeWidth n) + 1 := by omega
            have : 3 * 2 ^ (activeWidth n) + 1 ≤ 4 * 2 ^ (activeWidth n) := by omega
            omega
          omega
        omega
      omega
    rw [hFuelN, hFuelT]
    have hW' : 5 * activeWidth (syracuse n) ≤ 5 * (activeWidth n + 1) := by
      have hW1 : activeWidth (syracuse n) ≤ activeWidth n + 1 := hW
      nlinarith
    omega
  have hStep2 : lyapunovPhi (syracuseIter 2 n) ≤ lyapunovPhi (syracuse n) - 5 := by
    simp [syracuseIter]
    exact case1_5mod8_descends (syracuse n) (by omega) (syracuse_odd n) hT5
  omega

/-- Case 3b: n ≡ 3 (mod 8), m odd → T(n) ≡ 1, k ≤ 3 -/
theorem case3b_3mod8_m_odd (n : Nat) (hn : n > 1) (hodd : n % 2 = 1)
    (hmod : n % 8 = 3) (hOdd : (n / 8) % 2 = 1) :
    ∃ k, 1 ≤ k ∧ k ≤ 3 ∧ lyapunovPhi (syracuseIter k n) < lyapunovPhi n := by
  have hT1 : syracuse n % 8 = 1 := by
    have hm : n = 8 * (n / 8) + 3 := by
      have h := Nat.div_add_mod n 8
      omega
    have hTval : syracuse n = 12 * (n / 8) + 5 := by
      unfold syracuse
      have hs1 : val2 (3 * n + 1) = 1 := by
        have h2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
        rw [h2, val2_two_mul _ (by omega)]
        have hOdd' : ((3 * n + 1) / 2) % 2 = 1 := by omega
        exact val2_odd_eq_zero _ hOdd'
      rw [hs1, Nat.pow_one]
      rw [hm]
      omega
    rw [hTval, hOdd]
    omega
  -- T(n) ≡ 1 mod 8: Case 2 applies with k ≤ 2 more steps
  have hCase2 := case2_1mod8_descends (syracuse n) (by omega) (syracuse_odd n) hT1
  obtain ⟨k2, hk21, hk22, hdrop⟩ := hCase2
  refine ⟨k2 + 1, by omega, by omega, ?_⟩
  have hStep1 : lyapunovPhi (syracuse n) ≤ lyapunovPhi n + 3 := by
    -- same bound as Case 3a step 1
    unfold lyapunovPhi
    have hFuelN : val2 (n + 1) = 2 := by
      have h : n + 1 = 4 * ((n + 1) / 4) := by omega
      rw [h, val2_four_mul _ (by omega)]
      have hOdd' : ((n + 1) / 4) % 2 = 1 := by omega
      exact Nat.succ_eq_add_one (val2_odd_eq_zero _ hOdd')
    have hFuelT : val2 (syracuse n + 1) = 1 := by
      have hTval : syracuse n = 12 * (n / 8) + 5 := by
        unfold syracuse
        have hs1 : val2 (3 * n + 1) = 1 := by
          have h2 : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
          rw [h2, val2_two_mul _ (by omega)]
          have hOdd' : ((3 * n + 1) / 2) % 2 = 1 := by omega
          exact val2_odd_eq_zero _ hOdd'
        rw [hs1, Nat.pow_one]
        have hm : n = 8 * (n / 8) + 3 := by
          have h := Nat.div_add_mod n 8
          omega
        rw [hm]
        omega
      have hPlus : syracuse n + 1 = 2 * (6 * (n / 8) + 3) := by
        rw [hTval]; omega
      rw [hPlus, val2_two_mul _ (by omega)]
      have hOdd' : (6 * (n / 8) + 3) % 2 = 1 := by omega
      exact val2_odd_eq_zero _ hOdd'
    have hW : activeWidth (syracuse n)   
