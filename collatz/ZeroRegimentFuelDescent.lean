/-
  collatz/ZeroRegimentFuelDescent.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Fuel Exhaustion, Spine Depletion (7 mod 8 -> 3 mod 8 -> 1/5 mod 8),
  Contractive 5 mod 8 Pin, and Unified Pin-Exit Contraction.
  Axiom Audit Target: [propext, Quot.sound]
  Author: James Dean (JackyReaps)
-/
import ZeroRegimentCarrySync

namespace ZeroRegimentFuelDescent

open ZeroRegimentHypercube
open ZeroRegimentAffineCutoff
open ZeroRegimentCarrySync
open CollatzTransducer

/-! ### Section 0: Pure-Init 2-Adic & ActiveWidth Helpers -/

private theorem two_pow_val2_dvd_self (m : Nat) (hm : 0 < m) :
    2 ^ val2 m ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases heven : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hdiv_pos : 0 < m / 2 := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self hm (by decide)
      have h_ih := ih (m / 2) hdiv_lt hdiv_pos
      have hval : val2 m = val2 (m / 2) + 1 := by
        have h := val2_two_mul (m / 2) hdiv_pos
        rw [← hm_eq] at h
        exact h
      rw [hval, Nat.pow_succ]
      have hmul : 2 ^ val2 (m / 2) * 2 ∣ (m / 2) * 2 :=
        Nat.mul_dvd_mul_right h_ih 2
      have hm_eq2 : m = (m / 2) * 2 := by omega
      rw [hm_eq2]
      exact hmul
    · have hodd : m % 2 = 1 := by omega
      have hval : val2 m = 0 := by
        cases m with
        | zero => omega
        | succ k =>
          unfold val2
          simp [hodd]
      rw [hval, Nat.pow_zero]
      exact Nat.one_dvd _

private theorem val2_eq_zero_of_odd (m : Nat) (hodd : m % 2 = 1) : val2 m = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    unfold val2
    simp [hodd]

private theorem val2_eq_one_of_mod4_two (m : Nat) (hmod : m % 4 = 2) : val2 m = 1 := by
  have hm_eq : m = 2 * (m / 2) := by omega
  have hhalf_odd : (m / 2) % 2 = 1 := by omega
  rw [hm_eq, val2_two_mul (m / 2) (by omega), val2_eq_zero_of_odd (m / 2) hhalf_odd]

private theorem val2_ge_three_of_mod8_zero (m : Nat) (hm : 0 < m) (hmod : m % 8 = 0) :
    3 ≤ val2 m := by
  have hm1 : m = 2 * (m / 2) := by omega
  have hm2 : m / 2 = 2 * (m / 4) := by omega
  have hm3 : m / 4 = 2 * (m / 8) := by omega
  rw [hm1, val2_two_mul (m / 2) (by omega),
      hm2, val2_two_mul (m / 4) (by omega),
      hm3, val2_two_mul (m / 8) (by omega)]
  omega

private theorem val2_three_mul_eq (m : Nat) (hm : 0 < m) :
    val2 (3 * m) = val2 m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases heven : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := by omega
      have h3m_eq : 3 * m = 2 * (3 * (m / 2)) := by omega
      have hdiv_pos : 0 < m / 2 := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self hm (by decide)
      calc
        val2 (3 * m)
          = val2 (2 * (3 * (m / 2))) := by rw [h3m_eq]
        _ = val2 (3 * (m / 2)) + 1 := val2_two_mul (3 * (m / 2)) (by omega)
        _ = val2 (m / 2) + 1 := by rw [ih (m / 2) hdiv_lt hdiv_pos]
        _ = val2 (2 * (m / 2)) := (val2_two_mul (m / 2) hdiv_pos).symm
        _ = val2 m := by rw [← hm_eq]
    · have hodd : m % 2 = 1 := by omega
      have h3odd : (3 * m) % 2 = 1 := by omega
      rw [val2_eq_zero_of_odd (3 * m) h3odd, val2_eq_zero_of_odd m hodd]

private theorem mod8_seven_of_val2_succ_ge3 (n : Nat) (hv : 3 ≤ val2 (n + 1)) :
    n % 8 = 7 := by
  have hdiv : 2 ^ val2 (n + 1) ∣ n + 1 := two_pow_val2_dvd_self (n + 1) (by omega)
  have h8_div : 2 ^ 3 ∣ 2 ^ val2 (n + 1) := Nat.pow_dvd_pow 2 hv
  have h8 : 8 ∣ n + 1 := Nat.dvd_trans h8_div hdiv
  obtain ⟨q, hq⟩ := h8
  omega

private theorem mod8_three_of_val2_succ_eq2 (n : Nat) (hv : val2 (n + 1) = 2) :
    n % 8 = 3 := by
  have hdiv : 2 ^ val2 (n + 1) ∣ n + 1 := two_pow_val2_dvd_self (n + 1) (by omega)
  rw [hv] at hdiv
  obtain ⟨q, hq⟩ := hdiv
  by_cases hq_even : q % 2 = 0
  · have h8_div : 8 ∣ n + 1 := ⟨q / 2, by omega⟩
    have hv3 : 3 ≤ val2 (n + 1) := val2_ge_three_of_mod8_zero (n + 1) (by omega) (by omega)
    omega
  · omega

private theorem syracuse_mod8_one_step (y : Nat) (hy1 : y % 8 = 1) :
    4 * syracuse y = 3 * y + 1 := by
  have hodd : y % 2 = 1 := by omega
  have h1 : 3 * y + 1 = 2 * ((3 * y + 1) / 2) := by omega
  have h2 : (3 * y + 1) / 2 = 2 * ((3 * y + 1) / 4) := by omega
  have hodd_q : ((3 * y + 1) / 4) % 2 = 1 := by omega
  have hv : val2 (3 * y + 1) = 2 := by
    rw [h1, val2_two_mul _ (by omega), h2, val2_two_mul _ (by omega),
        val2_eq_zero_of_odd _ hodd_q]
  have hstep := two_pow_val2_mul_syracuse y hodd
  rw [hv] at hstep
  exact hstep

private theorem activeWidth_le_of_lt_pow (m w : Nat) (hm : 1 ≤ m) (hlt : m < 2 ^ w) :
    activeWidth m ≤ w := by
  unfold activeWidth
  cases w with
  | zero => simp at hlt
  | succ w' =>
    have hlog : m.log2 < w' + 1 := (Nat.log2_lt (by omega)).2 hlt
    omega

private theorem activeWidth_monotone {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) :
    activeWidth a ≤ activeWidth b := by
  apply activeWidth_le_of_lt_pow a (activeWidth b) ha
  exact Nat.lt_of_le_of_lt hab (activeWidth_upper_bound b)

private theorem activeWidth_ge3_of_ge5 (n : Nat) (hn : 5 ≤ n) :
    3 ≤ activeWidth n := by
  have hlt : n < 2 ^ activeWidth n := activeWidth_upper_bound n
  cases hw : activeWidth n with
  | zero => rw [hw] at hlt; simp at hlt
  | succ d =>
    cases d with
    | zero => rw [hw] at hlt; simp at hlt
    | succ d' =>
      cases d' with
      | zero => rw [hw] at hlt; simp at hlt
      | succ d'' => omega

private theorem activeWidth_ge7_of_ge65 (n : Nat) (hn : 65 ≤ n) :
    7 ≤ activeWidth n := by
  have hlt : n < 2 ^ activeWidth n := activeWidth_upper_bound n
  have h64 : 2 ^ 6 = 64 := rfl
  cases Nat.lt_or_ge (activeWidth n) 7 with
  | inr hge7 => exact hge7
  | inl hlt7 =>
    have hw_le6 : activeWidth n ≤ 6 := by omega
    have hpow : 2 ^ activeWidth n ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw_le6
    omega

/-! ### Section 1: Theorem 1 — Stored Fuel Capacity -/

/-- For every odd n ≥ 1, ν₂(n + 1) ≤ activeWidth(n) -/
theorem val2_succ_le_activeWidth (n : Nat) (_hodd : n % 2 = 1) :
    val2 (n + 1) ≤ activeWidth n := by
  have hpos : 0 < n + 1 := by omega
  have hdiv : 2 ^ val2 (n + 1) ∣ n + 1 := two_pow_val2_dvd_self (n + 1) hpos
  have hle_succ : 2 ^ val2 (n + 1) ≤ n + 1 := Nat.le_of_dvd hpos hdiv
  have hn_lt : n < 2 ^ activeWidth n := activeWidth_upper_bound n
  have hle_pow : 2 ^ val2 (n + 1) ≤ 2 ^ activeWidth n := by omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_pow

/-! ### Section 2: Theorem 2 — Exact Spine Burn Law -/

/-- For every n ≡ 7 (mod 8), ν₂(3n + 1) = 1 and ν₂(T(n) + 1) = ν₂(n + 1) - 1 -/
theorem fuel_burn_7mod8 (n : Nat) (h7 : n % 8 = 7) :
    val2 (3 * n + 1) = 1 ∧ val2 (syracuse n + 1) = val2 (n + 1) - 1 := by
  have hodd : n % 2 = 1 := by omega
  have h3n_mod4 : (3 * n + 1) % 4 = 2 := by omega
  have hs : val2 (3 * n + 1) = 1 := val2_eq_one_of_mod4_two (3 * n + 1) h3n_mod4
  have hstep : 2 * syracuse n = 3 * n + 1 := by
    have h := two_pow_val2_mul_syracuse n hodd
    rw [hs, Nat.pow_one] at h
    exact h
  have h_succ_eq : 2 * (syracuse n + 1) = 3 * (n + 1) := by omega
  have hv_succ : val2 (2 * (syracuse n + 1)) = val2 (3 * (n + 1)) := by
    rw [h_succ_eq]
  rw [val2_two_mul (syracuse n + 1) (by omega),
      val2_three_mul_eq (n + 1) (by omega)] at hv_succ
  exact ⟨hs, by omega⟩

/-! ### Section 3: Theorem 3 — Bounded Spine Exhaustion -/

/-- Induction along the 7 mod 8 spine for 0 ≤ k ≤ v - 3 -/
theorem spine_burn_iter (n k : Nat) (_hodd : n % 2 = 1) (hk : k + 3 ≤ val2 (n + 1)) :
    syracuseIter k n % 8 = 7 ∧ val2 (syracuseIter k n + 1) = val2 (n + 1) - k := by
  induction k generalizing n with
  | zero =>
    have hv3 : 3 ≤ val2 (n + 1) := by omega
    have h7 : n % 8 = 7 := mod8_seven_of_val2_succ_ge3 n hv3
    rw [syracuseIter_zero]
    exact ⟨h7, by omega⟩
  | succ k ih =>
    have hv3 : 3 ≤ val2 (n + 1) := by omega
    have h7 : n % 8 = 7 := mod8_seven_of_val2_succ_ge3 n hv3
    have ⟨_hs, hburn⟩ := fuel_burn_7mod8 n h7
    have hodd' : syracuse n % 2 = 1 := syracuse_odd n
    have hk' : k + 3 ≤ val2 (syracuse n + 1) := by omega
    have ⟨h7_k, hv_k⟩ := ih (syracuse n) hodd' hk'
    have hShift : syracuseIter (k + 1) n = syracuseIter k (syracuse n) :=
      repeat_succ_apply syrNext k n
    rw [hShift]
    exact ⟨h7_k, by omega⟩

/-- Starting from ν₂(n + 1) = v ≥ 2, step v - 2 hits 3 mod 8 and step v - 1 hits 1 or 5 mod 8 -/
theorem bounded_7mod8_run (n : Nat) (hodd : n % 2 = 1) (hv : val2 (n + 1) ≥ 2) :
    syracuseIter (val2 (n + 1) - 2) n % 8 = 3 ∧
      (syracuseIter (val2 (n + 1) - 1) n % 8 = 1 ∨
       syracuseIter (val2 (n + 1) - 1) n % 8 = 5) := by
  generalize hv_def : val2 (n + 1) = v at hv ⊢
  have hz_mod8 : syracuseIter (v - 2) n % 8 = 3 := by
    cases Nat.eq_or_lt_of_le hv with
    | inl hv2 =>
      have hsub : v - 2 = 0 := by omega
      rw [hsub, syracuseIter_zero]
      exact mod8_three_of_val2_succ_eq2 n (by omega)
    | inr hv3 =>
      have hk_step : v - 2 = (v - 3) + 1 := by omega
      have hk_bound : (v - 3) + 3 ≤ val2 (n + 1) := by omega
      have ⟨h7_k, hv_k⟩ := spine_burn_iter n (v - 3) hodd hk_bound
      have ⟨_hs, hburn⟩ := fuel_burn_7mod8 (syracuseIter (v - 3) n) h7_k
      have hv_next : val2 (syracuse (syracuseIter (v - 3) n) + 1) = 2 := by omega
      have hOne : syracuseIter ((v - 3) + 1) n = syracuse (syracuseIter (v - 3) n) := by
        rw [syracuseIter_add 1 (v - 3) n]
        rfl
      rw [hk_step, hOne]
      exact mod8_three_of_val2_succ_eq2 _ hv_next
  have hv_step : v - 1 = (v - 2) + 1 := by omega
  have hy_mod8 :
      syracuseIter (v - 1) n % 8 = 1 ∨ syracuseIter (v - 1) n % 8 = 5 := by
    have hOne : syracuseIter ((v - 2) + 1) n = syracuse (syracuseIter (v - 2) n) := by
      rw [syracuseIter_add 1 (v - 2) n]
      rfl
    rw [hv_step, hOne]
    have hz_odd : syracuseIter (v - 2) n % 2 = 1 := by omega
    have h3z_mod4 : (3 * syracuseIter (v - 2) n + 1) % 4 = 2 := by omega
    have hs_z : val2 (3 * syracuseIter (v - 2) n + 1) = 1 :=
      val2_eq_one_of_mod4_two (3 * syracuseIter (v - 2) n + 1) h3z_mod4
    have hstep_z : 2 * syracuse (syracuseIter (v - 2) n) = 3 * syracuseIter (v - 2) n + 1 := by
      have h := two_pow_val2_mul_syracuse (syracuseIter (v - 2) n) hz_odd
      rw [hs_z, Nat.pow_one] at h
      exact h
    omega
  exact ⟨hz_mod8, hy_mod8⟩

/-! ### Section 4: Theorem 4 — Contractive 5 mod 8 Pin -/

/-- Every n ≡ 5 (mod 8) contracts activeWidth by ≥ 1 bit and resets fuel ≤ L(n) - 1 -/
theorem pin_5mod8_contracts_width (n : Nat) (h5 : n % 8 = 5) :
    activeWidth (syracuse n) ≤ activeWidth n - 1 ∧
      val2 (syracuse n + 1) ≤ activeWidth n - 1 := by
  have hodd : n % 2 = 1 := by omega
  have h3n_mod8 : (3 * n + 1) % 8 = 0 := by omega
  have hs_ge3 : 3 ≤ val2 (3 * n + 1) :=
    val2_ge_three_of_mod8_zero (3 * n + 1) (by omega) h3n_mod8
  have h2s_ge8 : 8 ≤ 2 ^ val2 (3 * n + 1) := by
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs_ge3
    have h8 : 2 ^ 3 = 8 := rfl
    omega
  have hstep : 2 ^ val2 (3 * n + 1) * syracuse n = 3 * n + 1 :=
    two_pow_val2_mul_syracuse n hodd
  have h8_le : 8 * syracuse n ≤ 3 * n + 1 := by
    have hmul := Nat.mul_le_mul_right (syracuse n) h2s_ge8
    omega
  have hn_ge5 : 5 ≤ n := by omega
  have hw_ge3 : 3 ≤ activeWidth n := activeWidth_ge3_of_ge5 n hn_ge5
  have hn_lt : n < 2 ^ activeWidth n := activeWidth_upper_bound n
  have hpow_split : 2 ^ activeWidth n = 2 ^ (activeWidth n - 1) * 2 := by
    have hw_eq : activeWidth n = (activeWidth n - 1) + 1 := by omega
    calc
      2 ^ activeWidth n
        = 2 ^ ((activeWidth n - 1) + 1) := by rw [hw_eq]
      _ = 2 ^ (activeWidth n - 1) * 2 := Nat.pow_succ _ _
  have hT_lt : syracuse n < 2 ^ (activeWidth n - 1) := by omega
  have hT_pos : 1 ≤ syracuse n := syracuse_pos n
  have hw_contract : activeWidth (syracuse n) ≤ activeWidth n - 1 :=
    activeWidth_le_of_lt_pow (syracuse n) (activeWidth n - 1) hT_pos hT_lt
  have hfuel_reset : val2 (syracuse n + 1) ≤ activeWidth n - 1 :=
    Nat.le_trans (val2_succ_le_activeWidth (syracuse n) (syracuse_odd n)) hw_contract
  exact ⟨hw_contract, hfuel_reset⟩

/-! ### Section 5: Theorem 5 — Unified Pin-Exit Contraction -/

/-- Every exit y ≡ 1 or 5 (mod 8) (y > 1) contracts width or exits to 3/7 mod 8 within ≤ 3 steps -/
theorem pin_exit_contracts_width (y : Nat) (hy_gt : y > 1)
    (hy_pin : y % 8 = 1 ∨ y % 8 = 5) :
    ∃ j : Nat, (j = 1 ∨ j = 2 ∨ j = 3) ∧
      ((activeWidth (syracuseIter j y) ≤ activeWidth y - 1 ∧
        val2 (syracuseIter j y + 1) ≤ activeWidth y - 1) ∨
       ((syracuseIter j y % 8 = 3 ∨ syracuseIter j y % 8 = 7) ∧
        syracuseIter j y < y)) := by
  have hIter1 : syracuseIter 1 y = syracuse y := rfl
  have hIter2 : syracuseIter 2 y = syracuse (syracuse y) := rfl
  have hIter3 : syracuseIter 3 y = syracuse (syracuse (syracuse y)) := rfl
  cases hy_pin with
  | inr hy5 =>
    refine ⟨1, Or.inl rfl, Or.inl ?_⟩
    rw [hIter1]
    exact pin_5mod8_contracts_width y hy5
  | inl hy1 =>
    have hy_odd : y % 2 = 1 := by omega
    have hy_ge9 : 9 ≤ y := by omega
    have hy1_step : 4 * syracuse y = 3 * y + 1 := syracuse_mod8_one_step y hy1
    have hy1_lt : syracuse y < y := by omega
    have hy1_odd : syracuse y % 2 = 1 := syracuse_odd y
    have hy1_pos : 1 ≤ syracuse y := syracuse_pos y
    by_cases hw1 : activeWidth (syracuse y) ≤ activeWidth y - 1
    · refine ⟨1, Or.inl rfl, Or.inl ?_⟩
      rw [hIter1]
      exact ⟨hw1, Nat.le_trans (val2_succ_le_activeWidth (syracuse y) hy1_odd) hw1⟩
    · have hw1_eq : activeWidth (syracuse y) = activeWidth y := by
        have hmono := activeWidth_monotone hy1_pos (Nat.le_of_lt hy1_lt)
        omega
      by_cases hmod1 : syracuse y % 8 = 3 ∨ syracuse y % 8 = 7
      · refine ⟨1, Or.inl rfl, Or.inr ?_⟩
        rw [hIter1]
        exact ⟨hmod1, hy1_lt⟩
      · have hy1_pin : syracuse y % 8 = 1 ∨ syracuse y % 8 = 5 := by omega
        cases hy1_pin with
        | inr hy1_5 =>
          have h2 := pin_5mod8_contracts_width (syracuse y) hy1_5
          rw [hw1_eq] at h2
          refine ⟨2, Or.inr (Or.inl rfl), Or.inl ?_⟩
          rw [hIter2]
          exact h2
        | inl hy1_1 =>
          have hy1_ge9 : 9 ≤ syracuse y := by omega
          have hy2_step : 4 * syracuse (syracuse y) = 3 * syracuse y + 1 :=
            syracuse_mod8_one_step (syracuse y) hy1_1
          have hy2_lt_y1 : syracuse (syracuse y) < syracuse y := by omega
          have hy2_lt : syracuse (syracuse y) < y := by omega
          have hy2_odd : syracuse (syracuse y) % 2 = 1 := syracuse_odd (syracuse y)
          have hy2_pos : 1 ≤ syracuse (syracuse y) := syracuse_pos (syracuse y)
          by_cases hw2 : activeWidth (syracuse (syracuse y)) ≤ activeWidth y - 1
          · refine ⟨2, Or.inr (Or.inl rfl), Or.inl ?_⟩
            rw [hIter2]
            exact ⟨hw2, Nat.le_trans (val2_succ_le_activeWidth _ hy2_odd) hw2⟩
          · have hw2_eq : activeWidth (syracuse (syracuse y)) = activeWidth y := by
              have hmono := activeWidth_monotone hy2_pos (Nat.le_of_lt hy2_lt)
              omega
            by_cases hmod2 : syracuse (syracuse y) % 8 = 3 ∨ syracuse (syracuse y) % 8 = 7
            · refine ⟨2, Or.inr (Or.inl rfl), Or.inr ?_⟩
              rw [hIter2]
              exact ⟨hmod2, hy2_lt⟩
            · have hy2_pin : syracuse (syracuse y) % 8 = 1 ∨ syracuse (syracuse y) % 8 = 5 := by omega
              cases hy2_pin with
              | inr hy2_5 =>
                have h3 := pin_5mod8_contracts_width (syracuse (syracuse y)) hy2_5
                rw [hw2_eq] at h3
                refine ⟨3, Or.inr (Or.inr rfl), Or.inl ?_⟩
                rw [hIter3]
                exact h3
              | inl hy2_1 =>
                have hy2_ge9 : 9 ≤ syracuse (syracuse y) := by omega
                have hy3_step : 4 * syracuse (syracuse (syracuse y)) =
                    3 * syracuse (syracuse y) + 1 :=
                  syracuse_mod8_one_step (syracuse (syracuse y)) hy2_1
                have hy3_odd : syracuse (syracuse (syracuse y)) % 2 = 1 :=
                  syracuse_odd _
                have hy3_pos : 1 ≤ syracuse (syracuse (syracuse y)) :=
                  syracuse_pos _
                have h64 : 64 * syracuse (syracuse (syracuse y)) = 27 * y + 37 := by omega
                have hy_ge65 : 65 ≤ y := by omega
                have hw_ge7 : 7 ≤ activeWidth y := activeWidth_ge7_of_ge65 y hy_ge65
                have hy_lt_pow : y < 2 ^ activeWidth y := activeWidth_upper_bound y
                have hpow_split : 2 ^ activeWidth y = 2 ^ (activeWidth y - 1) * 2 := by
                  have hw_eq : activeWidth y = (activeWidth y - 1) + 1 := by omega
                  calc
                    2 ^ activeWidth y
                      = 2 ^ ((activeWidth y - 1) + 1) := by rw [hw_eq]
                    _ = 2 ^ (activeWidth y - 1) * 2 := Nat.pow_succ _ _
                have hy3_lt_pow :
                    syracuse (syracuse (syracuse y)) < 2 ^ (activeWidth y - 1) := by omega
                have hw3 :
                    activeWidth (syracuse (syracuse (syracuse y))) ≤ activeWidth y - 1 :=
                  activeWidth_le_of_lt_pow _ (activeWidth y - 1) hy3_pos hy3_lt_pow
                refine ⟨3, Or.inr (Or.inr rfl), Or.inl ?_⟩
                rw [hIter3]
                exact ⟨hw3, Nat.le_trans (val2_succ_le_activeWidth _ hy3_odd) hw3⟩

/-! ### Section 6: Exact Isolation of `h_open_sync` -/

theorem collatz_unconditional
    (h_open_sync : ∀ n : Nat, n > 1 → n % 2 = 1 → ZeroRegimentCarrySync.OpenRegionCarrySync n) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 :=
  ZeroRegimentCarrySync.collatz_closed_of_open_carrySync h_open_sync

#print axioms collatz_unconditional

end ZeroRegimentFuelDescent

