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

/--
  Bounded-Shell State F_K:
  Anchors discrete states to a concrete shell depth K with irreducible unit scale 1,
  eliminating unanchored 0 and unbounded Peano `succ` free parameters.
-/
abbrev BoundedShellState (K : Nat) := { n : Nat // 1 ≤ n ∧ n < 2 ^ K }

/--
  Unit Scale Element in F_K (for K >= 1):
  The irreducible unit scale 1 resides in every non-empty graded shell F_K.
-/
def unitScale {K : Nat} (hK : 1 ≤ K) : BoundedShellState K :=
  ⟨1, Nat.le_refl 1, by
    have hpow : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    omega⟩

/--
  Lemma 0a (1 mod 4 Immediate Contraction Branch):
  If x ≡ 1 (mod 4), then 3x + 1 ≡ 0 (mod 4), guaranteeing v2(3x + 1) >= 2
  (i.e., a = v2(3^r * m - 1) >= 1).
-/
theorem mod4_one_drop_branch {x : Nat} (hx : x % 4 = 1) :
    (3 * x + 1) % 4 = 0 := by
  omega

/--
  Lemma 0b (3 mod 4 Single-Halving Ascending Branch):
  If x ≡ 3 (mod 4), then 3x + 1 ≡ 2 (mod 4), guaranteeing v2(3x + 1) = 1 strictly
  and forcing an ascending step T(x) = (3x + 1)/2 > x that burns one unit of streak fuel.
-/
theorem mod4_three_ascent_branch {x : Nat} (hx : x % 4 = 3) :
    (3 * x + 1) % 4 = 2 := by
  omega

/--
  Lemma 0c (Coprimality / Oddness of 3^r):
  For every streak length r, 3^r is odd (coprime to every power of 2).
-/
theorem three_pow_odd (r : Nat) : (3 ^ r) % 2 = 1 := by
  induction r with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/--
  Theorem 1 (Single-Cycle Contraction Threshold, 1 <= r <= 3):
  For any fuel-burn cycle with streak length 1 <= r <= 3 and terminal halving a >= 2,
  the multiplicative numerator 3^r is strictly bounded below the denominator 2^(a + r).
  No single cycle can expand unless r >= 4.
-/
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

/--
  Theorem 2 (Strict Scalar Cycle Descent for 1 <= r <= 3, a >= 2):
  Given an odd cycle entry state x0 = 2^r * m - 1 (with 1 <= r <= 3 and m >= 1)
  and terminal exit state x1 = (3^r * m - 1) / 2^a (with a >= 2), x1 < x0 strictly.
-/
theorem cycle_strict_descent_of_streak_le_three
    {r a m : Nat} (hr1 : 1 ≤ r) (hr : r ≤ 3) (ha : 2 ≤ a) (hm : 1 ≤ m) :
    (3 ^ r * m - 1) / 2 ^ a < 2 ^ r * m - 1 := by
  have h2a_ge4 : 4 ≤ 2 ^ a := by
    have : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  have h_gap : 3 ^ r + 2 ^ a ≤ 2 ^ (a + r) := by
    match r, hr1, hr with
    | 0, h, _ => omega
    | 1, _, _ =>
      have hpow1 : 2 ^ (a + 1) = 2 * 2 ^ a := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have h3 : 3 ^ 1 = 3 := rfl
      omega
    | 2, _, _ =>
      have hpow2 : 2 ^ (a + 2) = 4 * 2 ^ a := by
        calc
          2 ^ (a + 2) = 2 ^ a * 2 ^ 2 := Nat.pow_add 2 a 2
          _ = 2 ^ a * 4 := rfl
          _ = 4 * 2 ^ a := Nat.mul_comm (2 ^ a) 4
      have h9 : 3 ^ 2 = 9 := rfl
      omega
    | 3, _, _ =>
      have hpow3 : 2 ^ (a + 3) = 8 * 2 ^ a := by
        calc
          2 ^ (a + 3) = 2 ^ a * 2 ^ 3 := Nat.pow_add 2 a 3
          _ = 2 ^ a * 8 := rfl
          _ = 8 * 2 ^ a := Nat.mul_comm (2 ^ a) 8
      have h27 : 3 ^ 3 = 27 := rfl
      omega
    | n + 4, _, h => omega
  have h_gap_mul : (3 ^ r + 2 ^ a) * m ≤ 2 ^ (a + r) * m :=
    Nat.mul_le_mul_right m h_gap
  have h2a_le_2am : 2 ^ a ≤ 2 ^ a * m := by
    calc
      2 ^ a = 2 ^ a * 1 := (Nat.mul_one (2 ^ a)).symm
      _ ≤ 2 ^ a * m := Nat.mul_le_mul_left (2 ^ a) hm
  have hsplit : 2 ^ (a + r) * m = 2 ^ a * (2 ^ r * m) := by
    rw [Nat.pow_add, Nat.mul_assoc]
  have h_sum_le : 3 ^ r * m + 2 ^ a ≤ 2 ^ a * (2 ^ r * m) := by
    calc
      3 ^ r * m + 2 ^ a ≤ 3 ^ r * m + 2 ^ a * m := Nat.add_le_add_left h2a_le_2am (3 ^ r * m)
      _ = (3 ^ r + 2 ^ a) * m := (Nat.add_mul (3 ^ r) (2 ^ a) m).symm
      _ ≤ 2 ^ (a + r) * m := h_gap_mul
      _ = 2 ^ a * (2 ^ r * m) := hsplit
  have h2r_ge2 : 2 ≤ 2 ^ r := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
    omega
  have h2rm_ge2 : 2 ≤ 2 ^ r * m := by
    calc
      2 ≤ 2 ^ r := h2r_ge2
      _ = 2 ^ r * 1 := (Nat.mul_one (2 ^ r)).symm
      _ ≤ 2 ^ r * m := Nat.mul_le_mul_left (2 ^ r) hm
  have h2a_le_prod : 2 ^ a ≤ 2 ^ a * (2 ^ r * m) := by
    calc
      2 ^ a = 2 ^ a * 1 := (Nat.mul_one (2 ^ a)).symm
      _ ≤ 2 ^ a * (2 ^ r * m) := Nat.mul_le_mul_left (2 ^ a) (by omega)
  have h3rm_ge1 : 1 ≤ 3 ^ r * m := by
    have h3r : 1 ≤ 3 ^ r := Nat.pow_pos (by omega)
    calc
      1 = 1 * 1 := rfl
      _ ≤ 3 ^ r * 1 := Nat.mul_le_mul_right 1 h3r
      _ ≤ 3 ^ r * m := Nat.mul_le_mul_left (3 ^ r) hm
  have hmul_sub : 2 ^ a * (2 ^ r * m - 1) = 2 ^ a * (2 ^ r * m) - 2 ^ a := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h_sub_ineq : 3 ^ r * m - 1 < 2 ^ a * (2 ^ r * m - 1) := by
    have h_lt1 : 3 ^ r * m - 1 < 3 ^ r * m := by omega
    have h_add : (3 ^ r * m - 1) + 2 ^ a < (2 ^ a * (2 ^ r * m) - 2 ^ a) + 2 ^ a := by
      rw [Nat.sub_add_cancel h2a_le_prod]
      calc
        (3 ^ r * m - 1) + 2 ^ a < 3 ^ r * m + 2 ^ a := Nat.add_lt_add_right h_lt1 (2 ^ a)
        _ ≤ 2 ^ a * (2 ^ r * m) := h_sum_le
    rw [hmul_sub]
    exact Nat.lt_of_add_lt_add_right h_add
  exact Nat.div_lt_of_lt_mul h_sub_ineq

/--
  Corollary 2b (Bounded-Shell Unconditional Cycle Descent):
  For any entry state x0 = 2^r * m - 1 inside a bounded shell F_K (with 1 <= r <= 3,
  a >= 2, m >= 1, and 2^a | 3^r * m - 1), the exit state x1 remains strictly inside F_K
  and satisfies x1.val < x0.val without any external Peano `succ` assumptions.
-/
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

/--
  Theorem 3 (Exact Fuel-Regeneration Carry Equation):
  If a fuel-burn cycle exits at x1 = (3^r * m - 1) / 2^a (with 2^a | 3^r * m - 1)
  and enters the next cycle with streak fuel r_next, i.e., x1 + 1 = 2^r_next * m_next,
  then the cycle quotient m satisfies the exact 2-adic carry equation:
    3^r * m + 2^a - 1 = 2^(a + r_next) * m_next.
-/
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

/--
  Corollary 4 (2-Adic Lower Divisibility Lock):
  2^(a + r_next) divides (3^r * m + 2^a - 1).
-/
theorem fuel_regeneration_divisibility
    {r a m r_next m_next : Nat}
    (hdiv : 2 ^ a ∣ (3 ^ r * m - 1))
    (h3rm : 1 ≤ 3 ^ r * m)
    (hnext : (3 ^ r * m - 1) / 2 ^ a + 1 = 2 ^ r_next * m_next) :
    2 ^ (a + r_next) ∣ (3 ^ r * m + 2 ^ a - 1) := by
  refine ⟨m_next, ?_⟩
  exact fuel_regeneration_carry_equation hdiv h3rm hnext

/--
  Theorem 5 (Exact 2-Adic Parity Upper Lock):
  When m_next is odd (m_next % 2 = 1), 2^(a + r_next + 1) strictly does NOT
  divide (3^r * m + 2^a - 1), locking m to a unique residue class mod 2^(a + r_next + 1).
-/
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

/--
  Helper Lemma (Odd Cancellation Modulo 2^k):
  If c is odd and 2^k | c * d, then 2^k | d.
-/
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

/--
  Theorem 6 (Unique Modular Residue Lock Modulo 2^(a + r_next + 1)):
  Any two quotients m1 <= m2 generating odd next-cycle quotients m1_next, m2_next
  for the same (r, a, r_next) transition must be congruent modulo 2^(a + r_next + 1).
-/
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

/--
  Verified Multi-Cycle Witness W = 1 (x0 = 719, m1 = 45 mod 2^7):
  Survives one (r=4, a=2) cycle to x1 = 911 (r2 = 4, m2 = 57), then drops to r3 = 1 (x2 = 577).
-/
theorem witness_W1_719 :
    2 ^ 4 * 45 - 1 = 719 ∧
    (3 ^ 4 * 45 - 1) / 2 ^ 2 = 911 ∧
    911 + 1 = 2 ^ 4 * 57 ∧
    3 ^ 4 * 45 + 2 ^ 2 - 1 = 2 ^ 6 * 57 ∧
    57 % 2 = 1 ∧
    (3 ^ 4 * 57 - 1) / 2 ^ 3 = 577 := by
  decide

/--
  Verified Multi-Cycle Witness W = 2 (x0 = 53967, m1 = 3373 mod 2^13):
  Survives two consecutive (r=4, a=2) cycles: 53967 -> 68303 -> 86447 (r3 = 4, m3 = 5403).
-/
theorem witness_W2_53967 :
    2 ^ 4 * 3373 - 1 = 53967 ∧
    (3 ^ 4 * 3373 - 1) / 2 ^ 2 = 68303 ∧
    68303 + 1 = 2 ^ 4 * 4269 ∧
    (3 ^ 4 * 4269 - 1) / 2 ^ 2 = 86447 ∧
    86447 + 1 = 2 ^ 4 * 5403 ∧
    5403 % 2 = 1 := by
  decide

/--
  Verified Multi-Cycle Witness W = 3 (x0 = 5427919, m1 = 339245 mod 2^19):
  Survives three consecutive (r=4, a=2) cycles: 5427919 -> 6869711 -> 8694479 -> 11003951.
-/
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

/- Axiom audit -/
#print axioms mod4_one_drop_branch
#print axioms mod4_three_ascent_branch
#print axioms three_pow_odd
#print axioms three_pow_lt_two_pow_cycle
#print axioms cycle_strict_descent_of_streak_le_three
#print axioms bounded_shell_cycle_descent
#print axioms fuel_regeneration_carry_equation
#print axioms fuel_regeneration_divisibility
#print axioms fuel_regeneration_exact_two_adic_lock
#print axioms two_pow_dvd_of_odd_mul
#print axioms fuel_regeneration_unique_residue_mod
#print axioms witness_W1_719
#print axioms witness_W2_53967
#print axioms witness_W3_5427919

end ZeroRegimentCarry
