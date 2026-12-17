/-
  collatz/ZeroRegimentAffineCutoff.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Iterated Syracuse Affine Identity, 2^S_k Congruence Lock,
  Strengthened Offset Bound, and Shell-Capacity Cutoff Descent.
  Axiom Audit Target: [propext, Quot.sound]
  Author: James Dean (JackyReaps)
-/
import ZeroRegimentHypercube

namespace ZeroRegimentAffineCutoff

open ZeroRegimentHypercube
open CollatzTransducer

/-! ### Section 0: Core Valuation & Step Helpers -/

theorem val2_three_mul_add_one_ge_one (n : Nat) (_hodd : n % 2 = 1) :
    1 ≤ val2 (3 * n + 1) := by
  have hEven : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
  rw [hEven, val2_two_mul _ (by omega)]
  omega

theorem two_pow_val2_mul_syracuse (n : Nat) (_hodd : n % 2 = 1) :
    2 ^ val2 (3 * n + 1) * syracuse n = 3 * n + 1 := by
  rw [Nat.mul_comm]
  exact syracuse_mul_pow_val2 n

/-! ### Section 1: Iterated Affine Definitions -/

/-- Cumulative 2-adic valuation S_k(n) over k Syracuse steps -/
def cumVal2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => val2 (3 * n + 1) + cumVal2 k (syracuse n)

/-- Accumulated affine offset C_k(n) over k Syracuse steps -/
def affineOffset : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => 3 ^ k + 2 ^ val2 (3 * n + 1) * affineOffset k (syracuse n)

/-- Lower bound: S_k(n) ≥ k for all odd n -/
theorem cumVal2_ge_steps (k n : Nat) (hodd : n % 2 = 1) :
    k ≤ cumVal2 k n := by
  induction k generalizing n with
  | zero => exact Nat.zero_le 0
  | succ k ih =>
    unfold cumVal2
    have hs1 : 1 ≤ val2 (3 * n + 1) := val2_three_mul_add_one_ge_one n hodd
    have hIH := ih (syracuse n) (syracuse_odd n)
    omega

/-- Iteration composition lemma: T^{k + m}(n) = T^m(T^k(n)) -/
theorem syracuseIter_add_comm (k m n : Nat) :
    syracuseIter (k + m) n = syracuseIter m (syracuseIter k n) := by
  rw [Nat.add_comm]
  exact ZeroRegimentHypercube.syracuseIter_add m k n

/-! ### Section 2: Theorem 1 — Iterated Syracuse Affine Identity -/

theorem syracuseIter_affine_identity (k n : Nat) (hodd : n % 2 = 1) :
    2 ^ (cumVal2 k n) * syracuseIter k n = 3 ^ k * n + affineOffset k n := by
  induction k generalizing n with
  | zero =>
    rw [syracuseIter_zero, cumVal2, affineOffset]
    omega
  | succ k ih =>
    have hShift : syracuseIter (k + 1) n = syracuseIter k (syracuse n) :=
      repeat_succ_apply syrNext k n
    rw [hShift, cumVal2, affineOffset]
    have hStep : 2 ^ val2 (3 * n + 1) * syracuse n = 3 * n + 1 :=
      two_pow_val2_mul_syracuse n hodd
    have hIH := ih (syracuse n) (syracuse_odd n)
    calc
      2 ^ (val2 (3 * n + 1) + cumVal2 k (syracuse n)) * syracuseIter k (syracuse n)
        = (2 ^ val2 (3 * n + 1) * 2 ^ cumVal2 k (syracuse n)) * syracuseIter k (syracuse n) := by
            rw [Nat.pow_add]
      _ = 2 ^ val2 (3 * n + 1) * (2 ^ cumVal2 k (syracuse n) * syracuseIter k (syracuse n)) := by
            rw [Nat.mul_assoc]
      _ = 2 ^ val2 (3 * n + 1) * (3 ^ k * syracuse n + affineOffset k (syracuse n)) := by
            rw [hIH]
      _ = 2 ^ val2 (3 * n + 1) * (3 ^ k * syracuse n) +
            2 ^ val2 (3 * n + 1) * affineOffset k (syracuse n) := by
            rw [Nat.mul_add]
      _ = 3 ^ k * (2 ^ val2 (3 * n + 1) * syracuse n) +
            2 ^ val2 (3 * n + 1) * affineOffset k (syracuse n) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ val2 (3 * n + 1)) (3 ^ k), Nat.mul_assoc]
      _ = 3 ^ k * (3 * n + 1) + 2 ^ val2 (3 * n + 1) * affineOffset k (syracuse n) := by
            rw [hStep]
      _ = (3 ^ k * (3 * n) + 3 ^ k * 1) + 2 ^ val2 (3 * n + 1) * affineOffset k (syracuse n) := by
            rw [Nat.mul_add]
      _ = (3 ^ (k + 1) * n + 3 ^ k) + 2 ^ val2 (3 * n + 1) * affineOffset k (syracuse n) := by
            rw [Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ]
      _ = 3 ^ (k + 1) * n + (3 ^ k + 2 ^ val2 (3 * n + 1) * affineOffset k (syracuse n)) := by
            rw [Nat.add_assoc]
/-! ### Section 3: Corollary 2 — Congruence Lock -/

theorem affine_congruence_lock (k n : Nat) (hodd : n % 2 = 1) :
    (3 ^ k * n + affineOffset k n) % 2 ^ (cumVal2 k n) = 0 := by
  rw [← syracuseIter_affine_identity k n hodd]
  exact Nat.mul_mod_right (2 ^ cumVal2 k n) (syracuseIter k n)

/-! ### Section 4: Lemma 3 — Strengthened Universal Offset Bound -/

theorem two_pow_mul_affineOffset_strengthened (k n : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1) :
    2 ^ k * affineOffset k n + 2 ^ (cumVal2 k n + k - 1) ≤ 3 ^ k * 2 ^ (cumVal2 k n) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [affineOffset, cumVal2, Nat.pow_zero, Nat.pow_one,
        Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      have hs1 : 1 ≤ val2 (3 * n + 1) := val2_three_mul_add_one_ge_one n hodd
      have h2s : 2 ≤ 2 ^ val2 (3 * n + 1) := by
        have h21 : 2 = 2 ^ 1 := rfl
        rw [h21]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs1
      have hSub : val2 (3 * n + 1) + 1 - 1 = val2 (3 * n + 1) := by omega
      rw [hSub]
      omega
    | succ k' =>
      have hm_ge1 : k' + 1 ≥ 1 := by omega
      generalize hm : k' + 1 = m at hm_ge1 ih ⊢
      simp only [affineOffset, cumVal2]
      have h_ih := ih (syracuse n) hm_ge1 (syracuse_odd n)
      have hs1 : 1 ≤ val2 (3 * n + 1) := val2_three_mul_add_one_ge_one n hodd
      have h2s : 2 ≤ 2 ^ val2 (3 * n + 1) := by
        have h21 : 2 = 2 ^ 1 := rfl
        rw [h21]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs1
      have hS_ge_m : m ≤ cumVal2 m (syracuse n) :=
        cumVal2_ge_steps m (syracuse n) (syracuse_odd n)
      have h2m_le_2S : 2 ^ m ≤ 2 ^ (cumVal2 m (syracuse n)) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS_ge_m
      have hAbsorb :
          2 ^ (m + 1) * 3 ^ m ≤
            3 ^ m * (2 ^ val2 (3 * n + 1) * 2 ^ (cumVal2 m (syracuse n))) := by
        calc
          2 ^ (m + 1) * 3 ^ m
            = 3 ^ m * (2 * 2 ^ m) := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_comm]
          _ ≤ 3 ^ m * (2 ^ val2 (3 * n + 1) * 2 ^ (cumVal2 m (syracuse n))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul h2s h2m_le_2S)
      have hExp :
          val2 (3 * n + 1) + (cumVal2 m (syracuse n) + m - 1) =
            val2 (3 * n + 1) + cumVal2 m (syracuse n) + (m + 1) - 1 := by
        have hv1 : 1 ≤ val2 (3 * n + 1) := hs1
        have hcm : 1 ≤ cumVal2 m (syracuse n) := by omega
        generalize hv : val2 (3 * n + 1) = v at hv1 ⊢
        generalize hc : cumVal2 m (syracuse n) = c at hcm ⊢
        omega
      have hSwap :
          2 ^ (m + 1) * (2 ^ val2 (3 * n + 1) * affineOffset m (syracuse n)) =
          2 * (2 ^ val2 (3 * n + 1) * (2 ^ m * affineOffset m (syracuse n))) := by
        calc
          2 ^ (m + 1) * (2 ^ val2 (3 * n + 1) * affineOffset m (syracuse n))
            = (2 * 2 ^ m) * (2 ^ val2 (3 * n + 1) * affineOffset m (syracuse n)) := by
                rw [Nat.pow_succ']
          _ = 2 * (2 ^ m * (2 ^ val2 (3 * n + 1) * affineOffset m (syracuse n))) := by
                rw [Nat.mul_assoc]
          _ = 2 * ((2 ^ m * 2 ^ val2 (3 * n + 1)) * affineOffset m (syracuse n)) := by
                rw [← Nat.mul_assoc (2 ^ m)]
          _ = 2 * ((2 ^ val2 (3 * n + 1) * 2 ^ m) * affineOffset m (syracuse n)) := by
                rw [Nat.mul_comm (2 ^ m) (2 ^ val2 (3 * n + 1))]
          _ = 2 * (2 ^ val2 (3 * n + 1) * (2 ^ m * affineOffset m (syracuse n))) := by
                rw [Nat.mul_assoc (2 ^ val2 (3 * n + 1))]
      have hPowTail :
          2 ^ (val2 (3 * n + 1) + cumVal2 m (syracuse n) + (m + 1) - 1) =
          2 ^ val2 (3 * n + 1) * 2 ^ (cumVal2 m (syracuse n) + m - 1) := by
        rw [← hExp, Nat.pow_add]
      have hLHS :
          2 ^ (m + 1) * (3 ^ m + 2 ^ val2 (3 * n + 1) * affineOffset m (syracuse n)) +
            2 ^ (val2 (3 * n + 1) + cumVal2 m (syracuse n) + (m + 1) - 1) =
          2 ^ (m + 1) * 3 ^ m +
            2 * (2 ^ val2 (3 * n + 1) * (2 ^ m * affineOffset m (syracuse n))) +
            2 ^ val2 (3 * n + 1) * 2 ^ (cumVal2 m (syracuse n) + m - 1) := by
        rw [Nat.mul_add, hSwap, hPowTail, Nat.add_assoc]
      have hAlign :
          2 ^ val2 (3 * n + 1) * (3 ^ m * 2 ^ (cumVal2 m (syracuse n))) =
          3 ^ m * (2 ^ val2 (3 * n + 1) * 2 ^ (cumVal2 m (syracuse n))) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ val2 (3 * n + 1)) (3 ^ m), Nat.mul_assoc]
      have hRHS :
          3 ^ (m + 1) * 2 ^ (val2 (3 * n + 1) + cumVal2 m (syracuse n)) =
          3 ^ m * (2 ^ val2 (3 * n + 1) * 2 ^ (cumVal2 m (syracuse n))) +
            2 * (2 ^ val2 (3 * n + 1) * (3 ^ m * 2 ^ (cumVal2 m (syracuse n)))) := by
        rw [Nat.pow_succ, Nat.pow_add, hAlign]
        omega
      have hScaleDist :
          2 ^ val2 (3 * n + 1) * (2 ^ m * affineOffset m (syracuse n)) +
            2 ^ val2 (3 * n + 1) * 2 ^ (cumVal2 m (syracuse n) + m - 1) ≤
          2 ^ val2 (3 * n + 1) * (3 ^ m * 2 ^ (cumVal2 m (syracuse n))) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ h_ih
      have hDouble :
          2 * (2 ^ val2 (3 * n + 1) * (2 ^ m * affineOffset m (syracuse n))) +
            2 ^ val2 (3 * n + 1) * 2 ^ (cumVal2 m (syracuse n) + m - 1) ≤
          2 * (2 ^ val2 (3 * n + 1) * (3 ^ m * 2 ^ (cumVal2 m (syracuse n)))) := by
        omega
      rw [hLHS, hRHS]
      omega

/-- Corollary: strict offset bound 2^k * C_k < 3^k * 2^S_k -/
theorem two_pow_mul_affineOffset_lt (k n : Nat) (hk : k ≥ 1) (hodd : n % 2 = 1) :
    2 ^ k * affineOffset k n < 3 ^ k * 2 ^ (cumVal2 k n) := by
  have h := two_pow_mul_affineOffset_strengthened k n hk hodd
  have hpos : 0 < 2 ^ (cumVal2 k n + k - 1) := Nat.pow_pos (by decide : 0 < 2)
  omega
/-! ### Section 5: Theorem 4 — Shell-Capacity Cutoff Descent -/

theorem shell_cutoff_descent (n k : Nat) (hodd : n % 2 = 1)
    (hgap : (2 ^ (cumVal2 k n) - 3 ^ k) * n > affineOffset k n) :
    n > syracuseIter k n := by
  have hId := syracuseIter_affine_identity k n hodd
  have hPos : 2 ^ (cumVal2 k n) > 3 ^ k := by
    cases Nat.lt_or_ge (3 ^ k) (2 ^ (cumVal2 k n)) with
    | inl hlt => exact hlt
    | inr hle =>
      have hSub : 2 ^ (cumVal2 k n) - 3 ^ k = 0 := Nat.sub_eq_zero_of_le hle
      rw [hSub, Nat.zero_mul] at hgap
      omega
  have hSplit :
      2 ^ (cumVal2 k n) * n =
        (2 ^ (cumVal2 k n) - 3 ^ k) * n + 3 ^ k * n := by
    calc
      2 ^ (cumVal2 k n) * n
        = ((2 ^ (cumVal2 k n) - 3 ^ k) + 3 ^ k) * n := by
            rw [Nat.sub_add_cancel (Nat.le_of_lt hPos)]
      _ = (2 ^ (cumVal2 k n) - 3 ^ k) * n + 3 ^ k * n := Nat.add_mul _ _ _
  have hRearr : 3 ^ k * n + affineOffset k n < 2 ^ (cumVal2 k n) * n := by
    omega
  have hT : 2 ^ (cumVal2 k n) * syracuseIter k n < 2 ^ (cumVal2 k n) * n := by
    rw [hId]
    exact hRearr
  exact Nat.lt_of_mul_lt_mul_left hT

/-! ### Section 6: Theorem 5 — Conditional Kernel Closure -/

def ThreeBlockCarrySync (n : Nat) : Prop :=
  ∃ k : Nat,
    1 ≤ k ∧
    k ≤ 3 * (activeWidth n + 2) ∧
    (2 ^ (cumVal2 k n) - 3 ^ k) * n > affineOffset k n

theorem collatz_closed_of_carrySync
    (hSync : ∀ n : Nat, n > 1 → n % 2 = 1 → ThreeBlockCarrySync n) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 := by
  intro n
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → m % 2 = 1 → ∃ M : Nat, syracuseIter M m = 1) n ?_
  intro m ih hm hodd_m
  by_cases h1 : m = 1
  · subst h1
    exact ⟨0, rfl⟩
  · obtain ⟨k, _hk1, _hk2, hgap⟩ := hSync m (by omega) hodd_m
    have hlt : syracuseIter k m < m := shell_cutoff_descent m k hodd_m hgap
    have hodd_k : (syracuseIter k m) % 2 = 1 := syracuseIter_odd k m hodd_m
    have hpos_k : 1 ≤ syracuseIter k m := syracuseIter_pos k m (by omega)
    obtain ⟨M', hM'⟩ := ih (syracuseIter k m) hlt hpos_k hodd_k
    refine ⟨k + M', ?_⟩
    rw [syracuseIter_add_comm, hM']

#print axioms collatz_closed_of_carrySync

end ZeroRegimentAffineCutoff
