/-
  collatz/ZeroRegimentLyapunov.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Active-Width Lyapunov Reduction & 3-Block Carry Synchronization.

  Axiom Audit Target: [propext, Quot.sound]
  Author: James Dean (JackyReaps)
-/

import ZeroRegimentCarry

namespace CollatzTransducer

/-! ### Section 1: Active Bit-Width & Carry-Buffer Register -/

/-- Active bit-length L(n) = ⌊log₂ n⌋ + 1 (matches binaryShell in Paper 01) -/
def activeWidth (n : Nat) : Nat := Nat.log2 n + 1

/-- Core log2 lower bound: 2^(Nat.log2 n) ≤ n for n ≥ 1 -/
theorem pow_log2_le_self (n : Nat) (hn : 1 ≤ n) : 2 ^ (Nat.log2 n) ≤ n := by
  revert hn
  refine Nat.strongRecOn n fun n ih hn => ?_
  by_cases h2 : n < 2
  · have : n = 1 := by omega
    subst this
    rw [Nat.log2]
    simp
  · have hLog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
      rw [Nat.log2]
      simp [show 2 ≤ n by omega]
    rw [hLog, Nat.pow_succ]
    have hIH := ih (n / 2) (by omega) (by omega)
    omega

/-- Core log2 upper bound: n < 2^(Nat.log2 n + 1) -/
theorem lt_pow_log2_succ_self (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  refine Nat.strongRecOn n fun n ih => ?_
  by_cases h2 : n < 2
  · cases n with
    | zero =>
      rw [Nat.log2]
      simp
    | succ k =>
      have : k = 0 := by omega
      subst this
      rw [Nat.log2]
      simp
  · have hLog : Nat.log2 n = Nat.log2 (n / 2) + 1 := by
      rw [Nat.log2]
      simp [show 2 ≤ n by omega]
    rw [hLog, Nat.pow_succ]
    have hIH := ih (n / 2) (by omega)
    omega

/-- Active carry register at the exact top-bit boundary L(n) -/
def activeCarryDebt (n : Nat) : Nat :=
  (3 * n + 1) / 2 ^ (activeWidth n)

/-- Theorem 1.1a: activeCarryDebt equals ⌊(3n + 1) / 2^L(n)⌋ -/
theorem activeCarryDebt_spec (n : Nat) :
    activeCarryDebt n = (3 * n + 1) / 2 ^ (activeWidth n) := rfl

/-- Theorem 1.1b: Active carry register is bounded by 2 -/
theorem activeCarryDebt_lt_three (n : Nat) :
    (3 * n + 1) / 2 ^ (activeWidth n) ≤ 2 := by
  have hTop : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
  have hMul : 3 * n + 1 < 2 ^ (activeWidth n) * 3 := by omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hMul)

/-- Theorem 1.1c: Active bit-width evolution under one Syracuse pass -/
theorem activeWidth_step_bound (n n' s : Nat) (_hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hStep : n' * 2 ^ s = 3 * n + 1) :
    activeWidth n' + s ≤ activeWidth n + 2 := by
  have hLow : 2 ^ (Nat.log2 n') ≤ n' := pow_log2_le_self n' hn'
  have hTop : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
  have hHigh : 3 * n + 1 < 2 ^ (activeWidth n + 2) := by
    have hPow4 : 2 ^ (activeWidth n + 2) = 4 * 2 ^ (activeWidth n) := by
      rw [Nat.pow_add, Nat.mul_comm]
    have hPos : 1 ≤ 2 ^ (activeWidth n) := Nat.pow_pos (by decide : 0 < 2)
    omega
  have hPow : 2 ^ (Nat.log2 n' + s) < 2 ^ (activeWidth n + 2) := by
    calc
      2 ^ (Nat.log2 n' + s) = 2 ^ (Nat.log2 n') * 2 ^ s := Nat.pow_add 2 _ _
      _ ≤ n' * 2 ^ s := Nat.mul_le_mul_right (2 ^ s) hLow
      _ = 3 * n + 1 := hStep
      _ < 2 ^ (activeWidth n + 2) := hHigh
  have hExp : Nat.log2 n' + s < activeWidth n + 2 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hPow
  unfold activeWidth at *
  omega

/-! ### Section 2: 4-Section Outer Cascade & Spine Exhaustion -/

/-- Exact 2-adic valuation v₂(m) defined recursively -/
def val2 : Nat → Nat
  | 0 => 0
  | m + 1 => if (m + 1) % 2 == 0 then 1 + val2 ((m + 1) / 2) else 0

/-- Single-step Syracuse map T(n) = (3n + 1) / 2^{v₂(3n + 1)} -/
def syrNext (n : Nat) : Nat :=
  (3 * n + 1) / 2 ^ (val2 (3 * n + 1))

/-- Helper: val2 (2 * m) = 1 + val2 m for m ≥ 1 -/
theorem val2_two_mul (m : Nat) (_hm : 1 ≤ m) : val2 (2 * m) = 1 + val2 m := by
  cases m with
  | zero => omega
  | succ k =>
    have hEq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hEq, val2]
    have hMod : ((2 * k + 1) + 1) % 2 == 0 := beq_iff_eq.mpr (by omega)
    have hDiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
    simp [hMod, hDiv]

/-- Helper: val2 m = 0 when m is odd -/
theorem val2_of_odd (m : Nat) (hodd : m % 2 = 1) : val2 m = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    rw [val2]
    have hNotEven : ¬((k + 1) % 2 == 0) := by
      intro h
      have := beq_iff_eq.mp h
      omega
    simp [hNotEven]

/-- Helper: multiplying by 3 preserves val2 since 3 is odd -/
theorem val2_three_mul (m : Nat) : val2 (3 * m) = val2 m := by
  refine Nat.strongRecOn m fun m ih => ?_
  cases m with
  | zero => rfl
  | succ k =>
    by_cases hEven : (k + 1) % 2 = 0
    · have h1Eq : k + 1 = 2 * ((k + 1) / 2) := by omega
      have h3Eq : 3 * (k + 1) = 2 * (3 * ((k + 1) / 2)) := by omega
      have hPos : 1 ≤ (k + 1) / 2 := by omega
      have h3Pos : 1 ≤ 3 * ((k + 1) / 2) := by omega
      calc
        val2 (3 * (k + 1)) = val2 (2 * (3 * ((k + 1) / 2))) := by rw [h3Eq]
        _ = 1 + val2 (3 * ((k + 1) / 2)) := val2_two_mul _ h3Pos
        _ = 1 + val2 ((k + 1) / 2) := by rw [ih ((k + 1) / 2) (by omega)]
        _ = val2 (2 * ((k + 1) / 2)) := (val2_two_mul _ hPos).symm
        _ = val2 (k + 1) := by rw [← h1Eq]
    · have h1Odd : (k + 1) % 2 = 1 := by omega
      have h3Odd : (3 * (k + 1)) % 2 = 1 := by omega
      rw [val2_of_odd _ h3Odd, val2_of_odd _ h1Odd]

/-- Section I step: n ≡ 7 (mod 8) implies v₂(3n + 1) = 1 and T(n) = (3n + 1) / 2 -/
theorem syrNext_7mod8 (n : Nat) (_hn : 1 ≤ n) (h7 : n % 8 = 7) :
    val2 (3 * n + 1) = 1 ∧ syrNext n = (3 * n + 1) / 2 := by
  have hEven : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
  have hPos : 1 ≤ (3 * n + 1) / 2 := by omega
  have hOdd : ((3 * n + 1) / 2) % 2 = 1 := by omega
  have hv : val2 (3 * n + 1) = 1 := by
    rw [hEven, val2_two_mul _ hPos, val2_of_odd _ hOdd]
  refine ⟨hv, ?_⟩
  unfold syrNext
  rw [hv, Nat.pow_one]

/-- Theorem 2.1: n ≡ 7 (mod 8) implies v₂(T(n) + 1) = v₂(n + 1) - 1 -/
theorem alpha_deplete (n : Nat) (hn : 1 ≤ n) (h7 : n % 8 = 7) :
    val2 (syrNext n + 1) = val2 (n + 1) - 1 := by
  rw [(syrNext_7mod8 n hn h7).2]
  have hEq : (3 * n + 1) / 2 + 1 = (3 * (n + 1)) / 2 := by omega
  rw [hEq]
  have hEven : 2 * ((3 * (n + 1)) / 2) = 3 * (n + 1) := by omega
  have hPos : 1 ≤ (3 * (n + 1)) / 2 := by omega
  have h2 := val2_two_mul ((3 * (n + 1)) / 2) hPos
  rw [hEven, val2_three_mul] at h2
  omega

/-- Helper: v₂(m + 1) ≥ 3 ↔ m % 8 = 7 -/
theorem val2_succ_ge3_iff_mod8_7 (m : Nat) :
    3 ≤ val2 (m + 1) ↔ m % 8 = 7 := by
  constructor
  · intro h
    cases h0 : m % 8 with
    | zero =>
      have : val2 (m + 1) = 0 := val2_of_odd (m + 1) (by omega)
      omega
    | succ r1 =>
      cases r1 with
      | zero =>
        have hEq : m + 1 = 2 * ((m + 1) / 2) := by omega
        rw [hEq, val2_two_mul _ (by omega), val2_of_odd _ (by omega)] at h
        omega
      | succ r2 =>
        cases r2 with
        | zero =>
          have : val2 (m + 1) = 0 := val2_of_odd (m + 1) (by omega)
          omega
        | succ r3 =>
          cases r3 with
          | zero =>
            have hEq1 : m + 1 = 2 * ((m + 1) / 2) := by omega
            have hEq2 : (m + 1) / 2 = 2 * ((m + 1) / 4) := by omega
            rw [hEq1, val2_two_mul _ (by omega), hEq2, val2_two_mul _ (by omega),
                val2_of_odd _ (by omega)] at h
            omega
          | succ r4 =>
            cases r4 with
            | zero =>
              have : val2 (m + 1) = 0 := val2_of_odd (m + 1) (by omega)
              omega
            | succ r5 =>
              cases r5 with
              | zero =>
                have hEq : m + 1 = 2 * ((m + 1) / 2) := by omega
                rw [hEq, val2_two_mul _ (by omega), val2_of_odd _ (by omega)] at h
                omega
              | succ r6 =>
                cases r6 with
                | zero =>
                  have : val2 (m + 1) = 0 := val2_of_odd (m + 1) (by omega)
                  omega
                | succ r7 => omega
  · intro h7
    have hEq1 : m + 1 = 2 * ((m + 1) / 2) := by omega
    have hEq2 : (m + 1) / 2 = 2 * ((m + 1) / 4) := by omega
    have hEq3 : (m + 1) / 4 = 2 * ((m + 1) / 8) := by omega
    rw [hEq1, val2_two_mul _ (by omega), hEq2, val2_two_mul _ (by omega),
        hEq3, val2_two_mul _ (by omega)]
    omega

/-- Helper: for odd m, v₂(m + 1) = 2 ↔ m % 8 = 3 -/
theorem val2_succ_eq2_iff_mod8_3 (m : Nat) (hodd : m % 2 = 1) :
    val2 (m + 1) = 2 ↔ m % 8 = 3 := by
  constructor
  · intro h
    have hNot7 : m % 8 ≠ 7 := by
      intro h7
      have hGe3 := (val2_succ_ge3_iff_mod8_7 m).mpr h7
      omega
    have hNot1 : m % 8 ≠ 1 := by
      intro h1
      have hEq : m + 1 = 2 * ((m + 1) / 2) := by omega
      rw [hEq, val2_two_mul _ (by omega), val2_of_odd _ (by omega)] at h
      omega
    have hNot5 : m % 8 ≠ 5 := by
      intro h5
      have hEq : m + 1 = 2 * ((m + 1) / 2) := by omega
      rw [hEq, val2_two_mul _ (by omega), val2_of_odd _ (by omega)] at h
      omega
    omega
  · intro h3
    have hEq1 : m + 1 = 2 * ((m + 1) / 2) := by omega
    have hEq2 : (m + 1) / 2 = 2 * ((m + 1) / 4) := by omega
    rw [hEq1, val2_two_mul _ (by omega), hEq2, val2_two_mul _ (by omega),
        val2_of_odd _ (by omega)]
/-- Helper: Nat.repeat shifts one step inward -/
theorem repeat_succ_apply (f : Nat → Nat) (k x : Nat) :
    Nat.repeat f (k + 1) x = Nat.repeat f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.repeat]
    exact congrArg f ih

/-- Theorem 2.2: Iterating syrNext k times from α(n) = k + 2 lands on 3 (mod 8) -/
theorem bounded_7mod8_run (k : Nat) (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1)
    (hα : val2 (n + 1) = k + 2) :
    (Nat.repeat syrNext k n) % 8 = 3 ∧ 1 ≤ Nat.repeat syrNext k n ∧
    (Nat.repeat syrNext k n) % 2 = 1 := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.repeat]
    exact ⟨(val2_succ_eq2_iff_mod8_3 n hodd).mp hα, hn, hodd⟩
  | succ k ih =>
    rw [repeat_succ_apply]
    have hGe3 : 3 ≤ val2 (n + 1) := by omega
    have h7 : n % 8 = 7 := (val2_succ_ge3_iff_mod8_7 n).mp hGe3
    have hStep := (syrNext_7mod8 n hn h7).2
    have hn' : 1 ≤ syrNext n := by omega
    have hodd' : (syrNext n) % 2 = 1 := by omega
    have hα' : val2 (syrNext n + 1) = k + 2 := by
      rw [alpha_deplete n hn h7]
      omega
    exact ih (syrNext n) hn' hodd' hα'

/-- Theorem 2.3: From 3 (mod 8), one step lands on 1 or 5 (mod 8) -/
theorem exit_3mod8_to_pin (n : Nat) (_hn : 1 ≤ n) (h3 : n % 8 = 3) :
    syrNext n = (3 * n + 1) / 2 ∧ (syrNext n % 8 = 1 ∨ syrNext n % 8 = 5) := by
  have hEven : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
  have hPos : 1 ≤ (3 * n + 1) / 2 := by omega
  have hOdd : ((3 * n + 1) / 2) % 2 = 1 := by omega
  have hv : val2 (3 * n + 1) = 1 := by
    rw [hEven, val2_two_mul _ hPos, val2_of_odd _ hOdd]
  have hStep : syrNext n = (3 * n + 1) / 2 := by
    unfold syrNext
    rw [hv, Nat.pow_one]
  refine ⟨hStep, ?_⟩
  rw [hStep]
  omega

/-! ### Section 3: Exact Spine Identity & Lyapunov Glide -/

/-- Theorem 3.1: 2^k * (T^k(n) + 1) = 3^k * (n + 1) -/
theorem spine_exact_identity (k : Nat) (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1)
    (hα : val2 (n + 1) = k + 2) :
    2 ^ k * (Nat.repeat syrNext k n + 1) = 3 ^ k * (n + 1) := by
  induction k generalizing n with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    rw [repeat_succ_apply]
    have hGe3 : 3 ≤ val2 (n + 1) := by omega
    have h7 : n % 8 = 7 := (val2_succ_ge3_iff_mod8_7 n).mp hGe3
    have hStep := (syrNext_7mod8 n hn h7).2
    have hn' : 1 ≤ syrNext n := by omega
    have hodd' : (syrNext n) % 2 = 1 := by omega
    have hα' : val2 (syrNext n + 1) = k + 2 := by
      rw [alpha_deplete n hn h7]
      omega
    have hIH := ih (syrNext n) hn' hodd' hα'
    have hOne : 2 * (syrNext n + 1) = 3 * (n + 1) := by omega
    calc
      2 ^ (k + 1) * (Nat.repeat syrNext k (syrNext n) + 1)
        = 2 * (2 ^ k * (Nat.repeat syrNext k (syrNext n) + 1)) := by
            rw [Nat.pow_succ', Nat.mul_assoc]
      _ = 2 * (3 ^ k * (syrNext n + 1)) := by rw [hIH]
      _ = 3 ^ k * (2 * (syrNext n + 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ k), Nat.mul_assoc]
      _ = 3 ^ k * (3 * (n + 1)) := by rw [hOne]
      _ = 3 ^ (k + 1) * (n + 1) := by
            rw [Nat.pow_succ, Nat.mul_assoc]

/-- Integer-scaled Lyapunov: Φ₅(n) = 5 * L(n) + 3 * (α(n) - 1) -/
def lyapunovPhi (n : Nat) : Nat :=
  5 * activeWidth n + 3 * (val2 (n + 1) - 1)

/-- Power bound: 3^k ≤ 2^((8k + 4) / 5) -/
theorem three_pow_le_two_pow_eight_fifths (k : Nat) :
    3 ^ k ≤ 2 ^ ((8 * k + 4) / 5) := by
  refine Nat.strongRecOn k fun k ih => ?_
  rcases k with _ | _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · decide
  · have hStep : 3 ^ (k + 5) = 3 ^ k * 243 := by
      rw [Nat.pow_add]
    have hExp : (8 * (k + 5) + 4) / 5 = (8 * k + 4) / 5 + 8 := by omega
    rw [hStep, hExp, Nat.pow_add]
    have hIH := ih k (by omega)
    have h243 : 243 ≤ 2 ^ 8 := by decide
    exact Nat.mul_le_mul hIH h243

/-- Theorem 3.2: Φ₅(T^k(n)) ≤ Φ₅(n) + 5 across any 7 mod 8 spine -/
theorem spine_glide_bound (k : Nat) (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1)
    (hα : val2 (n + 1) = k + 2) :
    lyapunovPhi (Nat.repeat syrNext k n) ≤ lyapunovPhi n + 5 := by
  have hRun := bounded_7mod8_run k n hn hodd hα
  have hEnd3 : (Nat.repeat syrNext k n) % 8 = 3 := hRun.1
  have hEndPos : 1 ≤ Nat.repeat syrNext k n := hRun.2.1
  have hEndOdd : (Nat.repeat syrNext k n) % 2 = 1 := hRun.2.2
  have hEndα : val2 (Nat.repeat syrNext k n + 1) = 2 :=
    (val2_succ_eq2_iff_mod8_3 (Nat.repeat syrNext k n) hEndOdd).mpr hEnd3
  have hSpine := spine_exact_identity k n hn hodd hα
  have hNPlus : n + 1 ≤ 2 ^ (activeWidth n) := by
    have hLt : n < 2 ^ (activeWidth n) := lt_pow_log2_succ_self n
    omega
  have h3Pow := three_pow_le_two_pow_eight_fifths k
  have hProd : 2 ^ k * (Nat.repeat syrNext k n + 1) ≤ 2 ^ ((8 * k + 4) / 5 + activeWidth n) := by
    calc
      2 ^ k * (Nat.repeat syrNext k n + 1) = 3 ^ k * (n + 1) := hSpine
      _ ≤ 2 ^ ((8 * k + 4) / 5) * 2 ^ (activeWidth n) := Nat.mul_le_mul h3Pow hNPlus
      _ = 2 ^ ((8 * k + 4) / 5 + activeWidth n) := (Nat.pow_add 2 _ _).symm
  have hLowEnd : 2 ^ (Nat.log2 (Nat.repeat syrNext k n)) ≤ Nat.repeat syrNext k n :=
    pow_log2_le_self (Nat.repeat syrNext k n) hEndPos
  have hPowLt : 2 ^ (k + Nat.log2 (Nat.repeat syrNext k n)) < 2 ^ ((8 * k + 4) / 5 + activeWidth n) := by
    calc
      2 ^ (k + Nat.log2 (Nat.repeat syrNext k n))
        = 2 ^ k * 2 ^ (Nat.log2 (Nat.repeat syrNext k n)) := Nat.pow_add 2 _ _
      _ ≤ 2 ^ k * Nat.repeat syrNext k n := Nat.mul_le_mul_left (2 ^ k) hLowEnd
      _ < 2 ^ k * (Nat.repeat syrNext k n + 1) := by
          have hPos2 : 0 < 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
          exact Nat.mul_lt_mul_of_pos_left (by omega) hPos2
      _ ≤ 2 ^ ((8 * k + 4) / 5 + activeWidth n) := hProd
  have hExpLt : k + Nat.log2 (Nat.repeat syrNext k n) < (8 * k + 4) / 5 + (Nat.log2 n + 1) := by
    unfold activeWidth at hPowLt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hPowLt
  have hDiv5 : 5 * ((8 * k + 4) / 5) ≤ 8 * k + 4 := Nat.mul_div_le (8 * k + 4) 5
  unfold lyapunovPhi activeWidth
  rw [hα, hEndα]
  omega

/-! ### Section 4: 3-Block Carry-Synchronization Target -/

/-- Target 4.1: Isolated 3-Block Carry-Synchronization Closure Condition -/
def ThreeBlockLyapunovDescent : Prop :=
  ∀ n : Nat, n > 1 → n % 2 = 1 →
    ∃ M : Nat, 1 ≤ M ∧ M ≤ 3 * (activeWidth n + 2) ∧
      lyapunovPhi (Nat.repeat syrNext M n) < lyapunovPhi n

end CollatzTransducer
