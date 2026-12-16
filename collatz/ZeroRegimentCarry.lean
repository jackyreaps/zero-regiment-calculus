/-
  collatz/ZeroRegimentCarry.lean
  Zero-dependency Lean 4 (v4.14.0) formal companion to Paper 07:
  - Bounded-shell representation (removing unanchored Peano `succ` free parameters)
  - Modulo-4 symmetry-breaking branches
  - Single-cycle contraction threshold (1 <= r <= 3, a >= 2)
  - Exact fuel-regeneration carry equation, exact parity upper lock, unique residue mod
  - Multi-cycle witnesses (W = 1, 2, 3) for (r = 4, a = 2) expansion
-/

import collatz.ZeroRegimentCollatz

namespace ZeroRegimentCarry

open ZeroRegimentCollatz

abbrev BoundedShellState (K : Nat) := { n : Nat // 1 ≤ n ∧ n < 2 ^ K }

def unitScale {K : Nat} (hK : 1 ≤ K) : BoundedShellState K :=
  ⟨1, Nat.le_refl 1, by
    have hpow : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    omega⟩

theorem mod4_one_drop_branch {x : Nat} (hx : x % 4 = 1) :
    (3 * x + 1) % 4 = 0 := by
  omega

theorem mod4_three_ascent_branch {x : Nat} (hx : x % 4 = 3) :
    (3 * x + 1) % 4 = 2 := by
  omega

theorem three_pow_odd (r : Nat) : (3 ^ r) % 2 = 1 := by
  induction r with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem three_pow_lt_two_pow_cycle {r a : Nat} (hr1 : 1 ≤ r) (hr : r ≤ 3) (ha : 2 ≤ a) :
    3 ^ r < 2 ^ (a + r) := by
  have hbase : 3 ^ r < 2 ^ (2 + r) := by
    match r, hr1, hr with
    | 0, h, _ => omega
    | 1, _, _ => decide
    | 2, _, _ => decide
    | 3, _, _ => decide
    | n + 4, _, h => omega
  have hmono : 2 ^ (2 + r) ≤ 2 ^ (a + r) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.lt_of_lt_of_le hbase hmono

theorem cycle_strict_descent_of_streak_le_three
    {r a m : Nat} (hr1 : 1 ≤ r) (hr : r ≤ 3) (ha : 2 ≤ a) (hm : 1 ≤ m) :
    (3 ^ r * m - 1) / 2 ^ a < 2 ^ r * m - 1 := by
  have hpow : 3 ^ r < 2 ^ (a + r) := three_pow_lt_two_pow_cycle hr1 hr ha
  have hpow_mul : 3 ^ r * m < 2 ^ (a + r) * m :=
    Nat.mul_lt_mul_of_pos_right hpow (by omega)
  have hsplit : 2 ^ (a + r) * m = 2 ^ a * (2 ^ r * m) := by
    rw [Nat.pow_add, Nat.mul_assoc]
  rw [hsplit] at hpow_mul
  have h2a_ge4 : 4 ≤ 2 ^ a := by
    have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  have h2r_ge2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
    omega
  have h2rm_ge2 : 2 ≤ 2 ^ r * m := by
    have : 2 ^ r * 1 ≤ 2 ^ r * m := Nat.mul_le_mul_left (2 ^ r) hm
    omega
  have h2a_le_prod : 2 ^ a ≤ 2 ^ a * (2 ^ r * m) := by
    have : 2 ^ a * 1 ≤ 2 ^ a * (2 ^ r * m) := Nat.mul_le_mul_left (2 ^ a) (by omega)
    omega
  have hmul_sub : 2 ^ a * (2 ^ r * m - 1) = 2 ^ a * (2 ^ r * m) - 2 ^ a := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h_sub_ineq : 3 ^ r * m - 1 < 2 ^ a * (2 ^ r * m - 1) := by
    calc
      3 ^ r * m - 1 ≤ 3 ^ r * m := Nat.sub_le (3 ^ r * m) 1
      _ < 2 ^ a * (2 ^ r * m) - 2 ^ a := by omega
      _ = 2 ^ a * (2 ^ r * m - 1) := hmul_sub.symm
  exact Nat.div_lt_of_lt_mul h_sub_ineq

theorem bounded_shell_cycle_descent
    {K r a m : Nat} (hr1 : 1 ≤ r) (hr : r ≤ 3) (ha : 2 ≤ a) (hm : 1 ≤ m)
    (hdiv : 2 ^ a ∣ (3 ^ r * m - 1))
    (hx0_lt : 2 ^ r * m - 1 < 2 ^ K) :
    ∃ x1 : BoundedShellState K, x1.val = (3 ^ r * m - 1) / 2 ^ a ∧ x1.val < 2 ^ r * m - 1 := by
  have hdesc : (3 ^ r * m - 1) / 2 ^ a < 2 ^ r * m - 1 :=
    cycle_strict_descent_of_streak_le_three hr1 hr ha hm
  have h3rm_ge3 : 3 ≤ 3 ^ r * m := by
    have h3r : 3 ^ 1 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr1
    have hmul : 3 ^ r * 1 ≤ 3 ^ r * m := Nat.mul_le_mul_left (3 ^ r) hm
    omega
  have hpos_val : 1 ≤ (3 ^ r * m - 1) / 2 ^ a := by
    rcases hdiv with ⟨q, hq⟩
    have h2a_pos : 0 < 2 ^ a := Nat.pow_pos (by omega)
    rw [hq, Nat.mul_div_cancel_left q h2a_pos]
    cases q with
    | zero =>
      rw [Nat.mul_zero] at hq
      omega
    | succ q' =>
      omega
  refine ⟨⟨(3 ^ r * m - 1) / 2 ^ a, hpos_val, Nat.lt_trans hdesc hx0_lt⟩, rfl, hdesc⟩

theorem fuel_regeneration_carry_equation
    {r a m r_next m_next : Nat}
    (hdiv : 2 ^ a ∣ (3 ^ r * m - 1))
    (h3rm : 1 ≤ 3 ^ r * m)
    (hnext : (3 ^ r * m - 1) / 2 ^ a + 1 = 2 ^ r_next * m_next) :
    3 ^ r * m + 2 ^ a - 1 = 2 ^ (a + r_next) * m_next := by
  have hmul : 2 ^ a * ((3 ^ r * m - 1) / 2 ^ a + 1) = 2 ^ a * (2 ^ r_next * m_next) :=
    congrArg (fun z => 2 ^ a * z) hnext
  rw [Nat.mul_add, Nat.mul_div_cancel' hdiv, Nat.mul_one] at hmul
  have hpow : 2 ^ a * (2 ^ r_next * m_next) = 2 ^ (a + r_next) * m_next := by
    rw [Nat.pow_add, Nat.mul_assoc]
  rw [hpow] at hmul
  omega

theorem fuel_regeneration_divisibility
    {r a m r_next m_next : Nat}
    (hdiv : 2 ^ a ∣ (3 ^ r * m - 1))
    (h3rm : 1 ≤ 3 ^ r * m)
    (hnext : (3 ^ r * m - 1) / 2 ^ a + 1 = 2 ^ r_next * m_next) :
    2 ^ (a + r_next) ∣ (3 ^ r * m + 2 ^ a - 1) := by
  refine ⟨m_next, ?_⟩
  exact fuel_regeneration_carry_equation hdiv h3rm hnext

theorem fuel_regeneration_exact_two_adic_lock
    {r a m r_next m_next : Nat}
    (hdiv : 2 ^ a ∣ (3 ^ r * m - 1))
    (h3rm : 1 ≤ 3 ^ r * m)
    (hnext : (3 ^ r * m - 1) / 2 ^ a + 1 = 2 ^ r_next * m_next)
    (hodd : m_next % 2 = 1) :
    ¬ (2 ^ (a + r_next + 1) ∣ (3 ^ r * m + 2 ^ a - 1)) := by
  intro hdiv_hi
  have heq : 3 ^ r * m + 2 ^ a - 1 = 2 ^ (a + r_next) * m_next :=
    fuel_regeneration_carry_equation hdiv h3rm hnext
  rw [heq] at hdiv_hi
  rcases hdiv_hi with ⟨q, hq⟩
  have hpow : 2 ^ (a + r_next + 1) = 2 ^ (a + r_next) * 2 := by
    rw [Nat.pow_succ]
  rw [hpow, Nat.mul_assoc] at hq
  have hpos : 0 < 2 ^ (a + r_next) := Nat.pow_pos (by omega)
  have hm_even : m_next = 2 * q := Nat.eq_of_mul_eq_mul_left hpos hq
  omega

theorem two_pow_dvd_of_odd_mul {k c d : Nat} (hc : c % 2 = 1) (hdvd : 2 ^ k ∣ c * d) :
    2 ^ k ∣ d := by
  induction k generalizing d with
  | zero =>
    exact Nat.one_dvd d
  | succ n ih =>
    rcases hdvd with ⟨q, hq⟩
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc] at hq
    have hc_decomp : c = 2 * (c / 2) + 1 := by omega
    have hd_decomp : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm
    have hd_mod : d % 2 = 0 := by
      have hcd : c * d = 2 * ((c / 2) * d + d / 2) + d % 2 := by
        calc
          c * d = (2 * (c / 2) + 1) * d := by rw [← hc_decomp]
          _ = 2 * ((c / 2) * d) + d := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          _ = 2 * ((c / 2) * d) + (2 * (d / 2) + d % 2) :=
            congrArg (fun z => 2 * ((c / 2) * d) + z) hd_decomp
          _ = 2 * ((c / 2) * d + d / 2) + d % 2 := by
            rw [← Nat.add_assoc, ← Nat.mul_add]
      omega
    have hd_eq : d = 2 * (d / 2) := by omega
    have hq' : 2 ^ n * q = c * (d / 2) := by
      have h2 : 2 * (2 ^ n * q) = 2 * (c * (d / 2)) := by
        calc
          2 * (2 ^ n * q) = c * d := hq.symm
          _ = c * (2 * (d / 2)) := congrArg (fun z => c * z) hd_eq
          _ = 2 * (c * (d / 2)) := Nat.mul_left_comm c 2 (d / 2)
      exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    have hd'_dvd : 2 ^ n ∣ d / 2 := ih ⟨q, hq'.symm⟩
    rcases hd'_dvd with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    calc
      d = 2 * (d / 2) := hd_eq
      _ = 2 * (2 ^ n * u) := by rw [hu]
      _ = (2 * 2 ^ n) * u := (Nat.mul_assoc 2 (2 ^ n) u).symm
      _ = 2 ^ (n + 1) * u := by rw [← hpow]

theorem fuel_regeneration_unique_residue_mod
    {r a m1 m2 r_next m1_next m2_next : Nat}
    (hm_le : m1 ≤ m2)
    (hdiv1 : 2 ^ a ∣ (3 ^ r * m1 - 1))
    (h3rm1 : 1 ≤ 3 ^ r * m1)
    (hnext1 : (3 ^ r * m1 - 1) / 2 ^ a + 1 = 2 ^ r_next * m1_next)
    (hodd1 : m1_next % 2 = 1)
    (hdiv2 : 2 ^ a ∣ (3 ^ r * m2 - 1))
    (h3rm2 : 1 ≤ 3 ^ r * m2)
    (hnext2 : (3 ^ r * m2 - 1) / 2 ^ a + 1 = 2 ^ r_next * m2_next)
    (hodd2 : m2_next % 2 = 1) :
    2 ^ (a + r_next + 1) ∣ (m2 - m1) := by
  have heq1 : 3 ^ r * m1 + 2 ^ a - 1 = 2 ^ (a + r_next) * m1_next :=
    fuel_regeneration_carry_equation hdiv1 h3rm1 hnext1
  have heq2 : 3 ^ r * m2 + 2 ^ a - 1 = 2 ^ (a + r_next) * m2_next :=
    fuel_regeneration_carry_equation hdiv2 h3rm2 hnext2
  have hm1_le_m2_next : m1_next ≤ m2_next := by
    have hmul_le : 2 ^ (a + r_next) * m1_next ≤ 2 ^ (a + r_next) * m2_next := by
      have : 3 ^ r * m1 ≤ 3 ^ r * m2 := Nat.mul_le_mul_left (3 ^ r) hm_le
      omega
    have hpos : 0 < 2 ^ (a + r_next) := Nat.pow_pos (by omega)
    exact Nat.le_of_mul_le_mul_left hmul_le hpos
  have hdiff : 3 ^ r * (m2 - m1) = 2 ^ (a + r_next) * (m2_next - m1_next) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  have heven_diff : 2 ∣ (m2_next - m1_next) := by
    omega
  rcases heven_diff with ⟨q, hq⟩
  have hdvd_prod : 2 ^ (a + r_next + 1) ∣ 3 ^ r * (m2 - m1) := by
    refine ⟨q, ?_⟩
    rw [hdiff, hq, Nat.pow_succ]
    exact (Nat.mul_assoc (2 ^ (a + r_next)) 2 q).symm
  exact two_pow_dvd_of_odd_mul (three_pow_odd r) hdvd_prod

theorem witness_W1_719 :
    2 ^ 4 * 45 - 1 = 719 ∧
    (3 ^ 4 * 45 - 1) / 2 ^ 2 = 911 ∧
    911 + 1 = 2 ^ 4 * 57 ∧
    3 ^ 4 * 45 + 2 ^ 2 - 1 = 2 ^ 6 * 57 ∧
    57 % 2 = 1 ∧
    (3 ^ 4 * 57 - 1) / 2 ^ 3 = 577 := by
  decide

theorem witness_W2_53967 :
    2 ^ 4 * 3373 - 1 = 53967 ∧
    (3 ^ 4 * 3373 - 1) / 2 ^ 2 = 68303 ∧
    68303 + 1 = 2 ^ 4 * 4269 ∧
    (3 ^ 4 * 4269 - 1) / 2 ^ 2 = 86447 ∧
    86447 + 1 = 2 ^ 4 * 5403 ∧
    5403 % 2 = 1 := by
  decide

theorem witness_W3_5427919 :
    2 ^ 4 * 339245 - 1 = 5427919 ∧
    (3 ^ 4 * 339245 - 1) / 2 ^ 2 = 6869711 ∧
    6869711 + 1 = 2 ^ 4 * 429357 ∧
    (3 ^ 4 * 429357 - 1) / 2 ^ 2 = 8694479 ∧
    8694479 + 1 = 2 ^ 4 * 543405 ∧
    (3 ^ 4 * 543405 - 1) / 2 ^ 2 = 11003951 ∧
    11003951 + 1 = 2 ^ 4 * 687747 ∧
    687747 % 2 = 1 := by
  decide

end ZeroRegimentCarry
