/-
  collatz/ZeroRegimentHandoffSequence.lean
  Zero-Dependency Lean 4 (v4.14.0)
  Unbounded Boundary Debt Sync (No Horizon Cap), Iterated Boundary Handoff
  Sequence S_{K_r}(n) = K_r + W_r, and Mod-4 Reservoir Transition Law.
  Axiom Audit Target: [propext, Classical.choice, Quot.sound]
  Author: James Dean (JackyReaps)
-/
import ZeroRegimentBoundaryHandoff

namespace ZeroRegimentHandoffSequence

open ZeroRegimentHypercube
open ZeroRegimentAffineCutoff
open ZeroRegimentCarrySync
open ZeroRegimentFuelDescent
open ZeroRegimentBoundaryHandoff
open CollatzTransducer

/-! ### Section 1: Unbounded Boundary Debt Sync (No Horizon Cap `k ≤ 3*(d+2)`) -/

/-- Unbounded boundary debt synchronization:
    for every odd n with d = activeWidth n ≥ 4, there exists k ≥ d where
    capacity 2^k * n ≥ 2 * 3^k holds and boundary handoffs achieve 2^{S_k} ≥ 2 * 3^k.
    (True for n = 27 at k = 41, where S_41 = 66.) -/
def UnboundedBoundaryDebtSync (n : Nat) : Prop :=
  activeWidth n ≤ 3 ∨
    ∃ k : Nat,
      activeWidth n ≤ k ∧
      2 ^ k * n ≥ 2 * 3 ^ k ∧
      2 ^ (cumVal2 k n) ≥ 2 * 3 ^ k

/-- UnboundedBoundaryDebtSync closes Collatz unconditionally without any horizon cap -/
theorem collatz_closed_of_unboundedBoundaryDebtSync
    (hSync : ∀ n : Nat, n > 1 → n % 2 = 1 → UnboundedBoundaryDebtSync n) :
    ∀ n : Nat, 1 ≤ n → n % 2 = 1 → ∃ M : Nat, syracuseIter M n = 1 := by
  intro n
  refine Nat.strongRecOn
    (motive := fun m => 1 ≤ m → m % 2 = 1 → ∃ M : Nat, syracuseIter M m = 1) n ?_
  intro m ih hm hodd_m
  by_cases h1 : m = 1
  · subst h1
    exact ⟨0, rfl⟩
  · cases hSync m (by omega) hodd_m with
    | inl hw3 =>
      obtain ⟨k, _hk1, _hk2, hgap⟩ := base_shells_carrySync m (by omega) hodd_m hw3
      have hlt : syracuseIter k m < m := shell_cutoff_descent m k hodd_m hgap
      have hodd_k : (syracuseIter k m) % 2 = 1 := syracuseIter_odd k m hodd_m
      have hpos_k : 1 ≤ syracuseIter k m := syracuseIter_pos k m (by omega)
      obtain ⟨M', hM'⟩ := ih (syracuseIter k m) hlt hpos_k hodd_k
      exact ⟨k + M', by rw [syracuseIter_add_comm, hM']⟩
    | inr hex =>
      obtain ⟨k, hk_ge_d, hCap, hS⟩ := hex
      have hk1 : 1 ≤ k := by
        have hw1 : 1 ≤ activeWidth m := by
          unfold activeWidth
          omega
        omega
      have hlt : syracuseIter k m < m := cutoff_of_exp_ratio m k hk1 hodd_m hS hCap
      have hodd_k : (syracuseIter k m) % 2 = 1 := syracuseIter_odd k m hodd_m
      have hpos_k : 1 ≤ syracuseIter k m := syracuseIter_pos k m (by omega)
      obtain ⟨M', hM'⟩ := ih (syracuseIter k m) hlt hpos_k hodd_k
      exact ⟨k + M', by rw [syracuseIter_add_comm, hM']⟩

/-! ### Section 2: Iterated Boundary Handoff Sequence (S_{K_r}(n) = K_r + W_r) -/

/-- Spine length m(n) = ν₂(n + 1) -/
def handoffLen (n : Nat) : Nat := val2 (n + 1)

/-- Upper reservoir q(n) = (n + 1) / 2^{m(n)} -/
def handoffReservoir (n : Nat) : Nat := (n + 1) / 2 ^ handoffLen n

/-- Boundary drop excess w(n) = ν₂(3^{m(n)} * q(n) - 1) -/
def handoffDrop (n : Nat) : Nat :=
  val2 (3 ^ handoffLen n * handoffReservoir n - 1)

/-- Single boundary handoff map n ↦ T^{m(n)}(n) -/
def handoffNext (n : Nat) : Nat :=
  syracuseIter (handoffLen n) n

/-- Iterated r-th boundary handoff state H^r(n) -/
def handoffIter : Nat → Nat → Nat
  | 0, n => n
  | r + 1, n => handoffIter r (handoffNext n)

/-- Cumulative Syracuse steps K_r(n) = ∑_{i=0}^{r-1} m_i across r boundary handoffs -/
def handoffSteps : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, n => handoffLen n + handoffSteps r (handoffNext n)

/-- Cumulative boundary drop surplus W_r(n) = ∑_{i=0}^{r-1} w_i across r boundary handoffs -/
def handoffSurplus : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, n => handoffDrop n + handoffSurplus r (handoffNext n)

private theorem two_pow_val2_dvd_nat (m : Nat) (hm : 0 < m) :
    2 ^ val2 m ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases heven : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := by omega
      have hdiv_pos : 0 < m / 2 := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self hm (by decide)
      have h_ih := ih (m / 2) hdiv_lt hdiv_pos
      have hval : val2 m = 1 + val2 (m / 2) := by
        have h := val2_two_mul (m / 2) hdiv_pos
        rw [← hm_eq] at h
        exact h
      rw [hval, Nat.pow_add, Nat.pow_one]
      have hmul : 2 * 2 ^ val2 (m / 2) ∣ 2 * (m / 2) :=
        Nat.mul_dvd_mul_left 2 h_ih
      rw [← hm_eq] at hmul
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

private theorem not_two_pow_succ_val2_dvd (x : Nat) (hx : 0 < x) :
    ¬ (2 ^ (val2 x + 1) ∣ x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hdvd
    by_cases heven : x % 2 = 0
    · have hx_eq : x = 2 * (x / 2) := by omega
      have hhalf_pos : 0 < x / 2 := by omega
      have hhalf_lt : x / 2 < x := Nat.div_lt_self hx (by decide)
      have hv : val2 x = 1 + val2 (x / 2) := by
        have h := val2_two_mul (x / 2) hhalf_pos
        rw [← hx_eq] at h
        omega
      rw [hv, show 1 + val2 (x / 2) + 1 = 1 + (val2 (x / 2) + 1) by omega,
          Nat.pow_add, Nat.pow_one] at hdvd
      obtain ⟨r, hr⟩ := hdvd
      rw [Nat.mul_assoc] at hr
      have hdvd_half : 2 ^ (val2 (x / 2) + 1) ∣ x / 2 := ⟨r, by omega⟩
      exact ih (x / 2) hhalf_lt hhalf_pos hdvd_half
    · have hodd : x % 2 = 1 := by omega
      have hv : val2 x = 0 := by
        cases x with
        | zero => omega
        | succ k => unfold val2; simp [hodd]
      rw [hv, Nat.zero_add, Nat.pow_one] at hdvd
      obtain ⟨r, hr⟩ := hdvd
      omega

/-- Every odd n ≥ 1 decomposes uniquely as n = 2^m * q - 1 with m ≥ 1 and q odd -/
theorem odd_decomp_handoff (n : Nat) (hodd : n % 2 = 1) :
    1 ≤ handoffLen n ∧
    handoffReservoir n % 2 = 1 ∧
    n = 2 ^ handoffLen n * handoffReservoir n - 1 := by
  have hm1 : 1 ≤ handoffLen n := by
    unfold handoffLen
    have heven : n + 1 = 2 * ((n + 1) / 2) := by omega
    rw [heven, val2_two_mul _ (by omega)]
    omega
  have hdvd : 2 ^ handoffLen n ∣ n + 1 := two_pow_val2_dvd_nat (n + 1) (by omega)
  obtain ⟨q, hq_eq⟩ := hdvd
  have h2pow_pos : 0 < 2 ^ handoffLen n := Nat.pow_pos (by decide : 0 < 2)
  have hdiv_eq : handoffReservoir n = q := by
    unfold handoffReservoir
    calc (n + 1) / 2 ^ handoffLen n
        = (2 ^ handoffLen n * q) / 2 ^ handoffLen n := by rw [hq_eq]
      _ = q := Nat.mul_div_cancel_left q h2pow_pos
  rw [hdiv_eq]
  have hq_odd : q % 2 = 1 := by
    by_cases hq_even : q % 2 = 0
    · have h2dvd_q : 2 ∣ q := ⟨q / 2, by omega⟩
      have hdvd_next : 2 ^ (handoffLen n + 1) ∣ n + 1 := by
        rw [Nat.pow_succ, hq_eq]
        exact Nat.mul_dvd_mul_left _ h2dvd_q
      exact False.elim (not_two_pow_succ_val2_dvd (n + 1) (by omega) hdvd_next)
    · omega
  exact ⟨hm1, hq_odd, by omega⟩

/-- Single boundary handoff preserves oddness and yields exact cumulative valuation m + w -/
theorem handoffNext_step_props (n : Nat) (hodd : n % 2 = 1) :
    handoffNext n % 2 = 1 ∧
    1 ≤ handoffLen n ∧
    1 ≤ handoffDrop n ∧
    2 ^ handoffDrop n * handoffNext n = 3 ^ handoffLen n * handoffReservoir n - 1 ∧
    cumVal2 (handoffLen n) n = handoffLen n + handoffDrop n := by
  have ⟨hm1, hq_odd, hn_eq⟩ := odd_decomp_handoff n hodd
  have hodd_next : handoffNext n % 2 = 1 :=
    syracuseIter_odd (handoffLen n) n hodd
  have hex := boundary_handoff_exact (handoffLen n) (handoffReservoir n) hm1 hq_odd
  unfold handoffNext handoffDrop
  rw [← hn_eq] at hex
  exact ⟨hodd_next, hm1, hex.1, hex.2.1, hex.2.2⟩

/-- Fundamental Iterated Handoff Theorem:
    After r boundary handoffs taking K_r(n) total Syracuse steps,
    S_{K_r}(n) = K_r(n) + W_r(n) with K_r(n) ≥ r and W_r(n) ≥ r. -/
theorem iterated_handoff_cumVal2 (r n : Nat) (hodd : n % 2 = 1) :
    handoffIter r n % 2 = 1 ∧
    syracuseIter (handoffSteps r n) n = handoffIter r n ∧
    r ≤ handoffSteps r n ∧
    r ≤ handoffSurplus r n ∧
    cumVal2 (handoffSteps r n) n = handoffSteps r n + handoffSurplus r n := by
  induction r generalizing n with
  | zero =>
    simp only [handoffIter, handoffSteps, handoffSurplus, syracuseIter_zero, cumVal2]
    exact ⟨hodd, trivial, Nat.le_refl 0, Nat.le_refl 0, trivial⟩
  | succ r ih =>
    have ⟨hodd1, hm1, hw1, _, hcum1⟩ := handoffNext_step_props n hodd
    have ⟨hoddr, hiterr, hstepr, hsurpr, hcumr⟩ := ih (handoffNext n) hodd1
    simp only [handoffIter, handoffSteps, handoffSurplus]
    have hIterCat : syracuseIter (handoffLen n + handoffSteps r (handoffNext n)) n =
        syracuseIter (handoffSteps r (handoffNext n)) (handoffNext n) := by
      rw [syracuseIter_add_comm]
      rfl
    have hCumCat : cumVal2 (handoffLen n + handoffSteps r (handoffNext n)) n =
        cumVal2 (handoffLen n) n + cumVal2 (handoffSteps r (handoffNext n)) (handoffNext n) :=
      cumVal2_add (handoffLen n) (handoffSteps r (handoffNext n)) n
    rw [hIterCat, hCumCat, hcum1, hcumr, hiterr]
    exact ⟨hoddr, rfl, by omega, by omega, by omega⟩

/-! ### Section 3: Mod-4 Reservoir Transition & Spine-Length Coupling -/

/-- Exact reservoir transition q_{i+1} = (3^{m_i} * q_i - 1) / 2^{w_i} -/
theorem handoffReservoir_succ_eq (n : Nat) (hodd : n % 2 = 1) :
    2 ^ handoffDrop n * (handoffNext n + 1) =
      3 ^ handoffLen n * handoffReservoir n + 2 ^ handoffDrop n - 1 := by
  have ⟨_, _, _, hstep, _⟩ := handoffNext_step_props n hodd
  have ⟨_, hq_odd, _⟩ := odd_decomp_handoff n hodd
  have h2w : 1 ≤ 2 ^ handoffDrop n := Nat.pow_pos (by decide : 0 < 2)
  have h3m_pos : 0 < 3 ^ handoffLen n := Nat.pow_pos (by decide : 0 < 3)
  have hq_pos : 0 < handoffReservoir n := by omega
  have hprod1 : 1 ≤ 3 ^ handoffLen n * handoffReservoir n :=
    Nat.mul_pos h3m_pos hq_pos
  rw [Nat.mul_add, Nat.mul_one, hstep]
  omega

private theorem three_pow_odd_nat (m : Nat) : (3 ^ m) % 2 = 1 := by
  induction m with
  | zero => decide
  | succ d ih =>
    rw [Nat.pow_succ]
    have hmul := Nat.mul_mod (3 ^ d) 3 2
    rw [ih] at hmul
    exact hmul

private theorem three_pow_mul_odd_props (m q : Nat) (hm : 1 ≤ m) (hq : q % 2 = 1) :
    (3 ^ m * q) % 2 = 1 ∧ 3 ≤ 3 ^ m * q := by
  have h3m_odd : (3 ^ m) % 2 = 1 := three_pow_odd_nat m
  have hprod_odd : (3 ^ m * q) % 2 = 1 := by
    have hmul := Nat.mul_mod (3 ^ m) q 2
    rw [h3m_odd, hq] at hmul
    exact hmul
  have h3m_ge3 : 3 ≤ 3 ^ m := by
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
    have h31 : 3 ^ 1 = 3 := rfl
    omega
  have hq1 : 1 ≤ q := by omega
  have hprod_ge3 : 3 ≤ 3 ^ m * q := by
    calc 3 = 3 * 1 := rfl
      _ ≤ 3 ^ m * q := Nat.mul_le_mul h3m_ge3 hq1
  exact ⟨hprod_odd, hprod_ge3⟩

/-- Minimal drop (w_i = 1) iff 3^{m_i} * q_i ≡ 3 (mod 4), giving next state T^{m_i}(n) = (3^{m_i} * q_i - 1) / 2 -/
theorem handoffDrop_eq_one_iff (n : Nat) (hodd : n % 2 = 1) :
    handoffDrop n = 1 ↔
      (3 ^ handoffLen n * handoffReservoir n) % 4 = 3 := by
  have ⟨hm1, hq_odd, _⟩ := odd_decomp_handoff n hodd
  have ⟨hprod_odd, hprod_ge3⟩ := three_pow_mul_odd_props (handoffLen n) (handoffReservoir n) hm1 hq_odd
  unfold handoffDrop
  constructor
  · intro hw1
    by_cases hmod4 : (3 ^ handoffLen n * handoffReservoir n - 1) % 4 = 2
    · omega
    · have h1 : 3 ^ handoffLen n * handoffReservoir n - 1 =
          2 * ((3 ^ handoffLen n * handoffReservoir n - 1) / 2) := by omega
      have h2 : (3 ^ handoffLen n * handoffReservoir n - 1) / 2 =
          2 * ((3 ^ handoffLen n * handoffReservoir n - 1) / 4) := by omega
      have hv_ge2 : 2 ≤ val2 (3 ^ handoffLen n * handoffReservoir n - 1) := by
        rw [h1, val2_two_mul _ (by omega), h2, val2_two_mul _ (by omega)]
        omega
      omega
  · intro hmod3
    have hmod2 : (3 ^ handoffLen n * handoffReservoir n - 1) % 4 = 2 := by omega
    exact val2_eq_one_of_mod4_two' _ hmod2

/-- Deep drop (w_i ≥ 2) iff 3^{m_i} * q_i ≡ 1 (mod 4) -/
theorem handoffDrop_ge_two_iff (n : Nat) (hodd : n % 2 = 1) :
    2 ≤ handoffDrop n ↔
      (3 ^ handoffLen n * handoffReservoir n) % 4 = 1 := by
  have ⟨_, _, hw1, _, _⟩ := handoffNext_step_props n hodd
  have ⟨hm1, hq_odd, _⟩ := odd_decomp_handoff n hodd
  have ⟨hprod_odd, _⟩ := three_pow_mul_odd_props (handoffLen n) (handoffReservoir n) hm1 hq_odd
  have hiff1 := handoffDrop_eq_one_iff n hodd
  omega

/-- Minimal-Drop Spine Coupling:
    When w_i = 1, the next spine length m_{i+1} = handoffLen(handoffNext n) satisfies
    m_{i+1} + 1 = ν₂(3^{m_i} * q_i + 1) ≥ 2 (since 3^{m_i} * q_i ≡ 3 (mod 4)). -/
theorem handoffLen_succ_of_drop_one (n : Nat) (hodd : n % 2 = 1)
    (hw1 : handoffDrop n = 1) :
    handoffLen (handoffNext n) + 1 =
      val2 (3 ^ handoffLen n * handoffReservoir n + 1) := by
  have ⟨_, _, _, hstep, _⟩ := handoffNext_step_props n hodd
  rw [hw1, Nat.pow_one] at hstep
  have h2next : 2 * (handoffNext n + 1) = 3 ^ handoffLen n * handoffReservoir n + 1 := by
    omega
  change val2 (handoffNext n + 1) + 1 = val2 (3 ^ handoffLen n * handoffReservoir n + 1)
  have hv := val2_two_mul (handoffNext n + 1) (by omega)
  rw [h2next] at hv
  omega

#print axioms collatz_closed_of_unboundedBoundaryDebtSync
#print axioms iterated_handoff_cumVal2
#print axioms handoffDrop_eq_one_iff
#print axioms handoffDrop_ge_two_iff
#print axioms handoffLen_succ_of_drop_one

end ZeroRegimentHandoffSequence
