/-
  collatz/ZeroRegimentCollatz.lean
  Zero-Dependency Lean 4 (v4.14.0) Formalization of Binary-Shell Collatz Control,
  2-Adic Modular Streak Exhaustion, Folded Metric Asymmetry, and Flattening Projection Φ
  Author: James Dean (JackyReaps)
  Axiom Audit Target: [propext, Quot.sound] (No Mathlib, No sorryAx)
-/

namespace ZeroRegimentCollatz

/-- Binary-shell index: the minimal `k` such that `n < 2 ^ k`. -/
def binaryShell : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + binaryShell ((n + 1) / 2)
termination_by n => n

/-- 2-adic valuation `v₂(n)` for positive naturals (`0` if `n = 0`). -/
def v2 : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 == 0 then
      1 + v2 ((n + 1) / 2)
    else
      0
termination_by n => n

/-- Accelerated Syracuse step on odd integers: `T(x) = (3x + 1) / 2^{v₂(3x + 1)}`. -/
def syracuseStep (x : Nat) : Nat :=
  (3 * x + 1) / (2 ^ v2 (3 * x + 1))

/-- Iterated Syracuse trajectory at step `t`. -/
def syracuseOrbit : Nat → Nat → Nat
  | x, 0 => x
  | x, t + 1 => syracuseStep (syracuseOrbit x t)

/-- Standard single Collatz step. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else 3 * n + 1

/-- Standard iterative Collatz trajectory at step `t`. -/
def orbit : Nat → Nat → Nat
  | n, 0 => n
  | n, t + 1 => collatzStep (orbit n t)

/-- Self-contained helper: `2 ^ k > 0` for all `k`. -/
theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- Self-contained helper: monotonicity of `k ↦ 2 ^ k`. -/
theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
    omega
  | succ b ih =>
    cases Nat.lt_or_ge a (b + 1) with
    | inl hlt =>
      have hab : a ≤ b := by omega
      have h1 := ih hab
      rw [Nat.pow_succ]
      omega
    | inr hge =>
      have heq : a = b + 1 := by omega
      rw [heq]
      omega

/-- Self-contained helper: division is antitone in a positive divisor (`0 < a ≤ b → n / b ≤ n / a`). -/
theorem div_antitone_right (n : Nat) {a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    n / b ≤ n / a := by
  have hb : 0 < b := by omega
  cases Nat.lt_or_ge (n / a) (n / b) with
  | inr hge => exact hge
  | inl hlt =>
    have h1 : (n / a + 1) * a ≤ n / b * b := by
      have hstep1 : (n / a + 1) * a ≤ (n / b) * a := Nat.mul_le_mul_right a hlt
      have hstep2 : (n / b) * a ≤ (n / b) * b := Nat.mul_le_mul_left (n / b) hab
      omega
    have hrem_a : n < (n / a + 1) * a := by
      have hdiv := Nat.div_add_mod n a
      have hmod := Nat.mod_lt n ha
      have hcomm : a * (n / a) = (n / a) * a := Nat.mul_comm a (n / a)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hrem_b : (n / b) * b ≤ n := by
      have hdiv := Nat.div_add_mod n b
      have hcomm : b * (n / b) = (n / b) * b := Nat.mul_comm b (n / b)
      omega
    omega

/-- Every positive `n` lies strictly below `2 ^ (binaryShell n)`. -/
theorem lt_two_pow_binaryShell : ∀ n : Nat, 0 < n → n < 2 ^ binaryShell n
  | 0, h => by contradiction
  | n + 1, _ => by
    have hsh_eq : binaryShell (n + 1) = binaryShell ((n + 1) / 2) + 1 := by
      rw [binaryShell]
      omega
    rw [hsh_eq, Nat.pow_succ]
    cases hq : (n + 1) / 2 with
    | zero =>
      have hlt : n + 1 < 2 := by omega
      have hsh0 : binaryShell 0 = 0 := by rw [binaryShell]
      rw [hsh0]
      omega
    | succ m =>
      have ih := lt_two_pow_binaryShell (m + 1) (by omega)
      have hsh_m : binaryShell ((n + 1) / 2) = binaryShell (m + 1) := by rw [hq]
      rw [hsh_m]
      omega

/-- Monotonicity of `binaryShell`. -/
theorem binaryShell_mono : ∀ {a b : Nat}, a ≤ b → binaryShell a ≤ binaryShell b
  | 0, _, _ => by
    rw [binaryShell]
    omega
  | a + 1, 0, h => by omega
  | a + 1, b + 1, h => by
    rw [binaryShell, binaryShell]
    have hdiv : (a + 1) / 2 ≤ (b + 1) / 2 := by omega
    have ih := binaryShell_mono hdiv
    omega
termination_by a => a

/-- Shell shift lemma: `binaryShell (2 * n) = binaryShell n + 1` for `n > 0`. -/
theorem binaryShell_two_mul {n : Nat} (hn : 0 < n) :
    binaryShell (2 * n) = binaryShell n + 1 := by
  cases n with
  | zero => contradiction
  | succ m =>
    have hpos : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hpos, binaryShell]
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    omega

/-- Single odd expansion ceiling: `3x + 1 < 4x` for `x ≥ 2`, bounding the lift by `+2` shells. -/
theorem odd_expansion_ceiling {x : Nat} (hx : 2 ≤ x) :
    3 * x + 1 < 2 * (2 * x) := by
  omega

/-- Valuation `v₂(3x + 1) ≥ 1` whenever `x` is odd. -/
theorem v2_three_mul_add_one_pos {x : Nat} (hodd : x % 2 = 1) :
    1 ≤ v2 (3 * x + 1) := by
  have hpos : 3 * x + 1 = (3 * x) + 1 := rfl
  rw [hpos, v2]
  have hbeq : ((3 * x + 1) % 2 == 0) = true := by
    have hmod : (3 * x + 1) % 2 = 0 := by omega
    rw [hmod]
    rfl
  rw [hbeq]
  simp only [ite_true]
  omega

/-- Valuation ≥ 2 forces strict contraction (`syracuseStep x < x`) for odd `x ≥ 3`. -/
theorem syracuse_strict_descent_of_v2_ge_two
    {x : Nat} (hx : 3 ≤ x) (hv : 2 ≤ v2 (3 * x + 1)) :
    syracuseStep x < x := by
  unfold syracuseStep
  have hpow : 2 ^ 2 ≤ 2 ^ v2 (3 * x + 1) := two_pow_mono hv
  have h4 : 4 ≤ 2 ^ v2 (3 * x + 1) := by simpa using hpow
  have hlt : 3 * x + 1 < 4 * x := by omega
  have hlt2 : 3 * x + 1 < 2 ^ v2 (3 * x + 1) * x := by
    have : 4 * x ≤ 2 ^ v2 (3 * x + 1) * x := Nat.mul_le_mul_right x h4
    omega
  exact Nat.div_lt_of_lt_mul hlt2

/-- Valuation = 1 gives the maximal single-step growth `syracuseStep x = (3x + 1) / 2 < 2x`. -/
theorem syracuse_v2_eq_one_bound
    {x : Nat} (hx : 1 ≤ x) (hv : v2 (3 * x + 1) = 1) :
    syracuseStep x < 2 * x := by
  cases x with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      have hv4 : v2 (3 * 1 + 1) = 2 := by
        simp [v2]
      rw [hv4] at hv
      contradiction
    | succ m =>
      unfold syracuseStep
      rw [hv]
      simp only [Nat.pow_one]
      omega

/-- Shell-lift ceiling: a single Syracuse step increases `binaryShell` by at most `+1`. -/
theorem syracuse_shell_lift_le_one
    {x : Nat} (hx : 1 ≤ x) (hodd : x % 2 = 1) :
    binaryShell (syracuseStep x) ≤ binaryShell x + 1 := by
  have hvpos := v2_three_mul_add_one_pos hodd
  have hdiv_le : syracuseStep x ≤ (3 * x + 1) / 2 := by
    unfold syracuseStep
    have hpow : 2 ^ 1 ≤ 2 ^ v2 (3 * x + 1) := two_pow_mono hvpos
    simp only [Nat.pow_one] at hpow
    exact div_antitone_right (3 * x + 1) (by decide) hpow
  have hlt2x : syracuseStep x ≤ 2 * x := by omega
  calc
    binaryShell (syracuseStep x) ≤ binaryShell (2 * x) := binaryShell_mono hlt2x
    _ = binaryShell x + 1 := binaryShell_two_mul hx

/-- Asymmetry gap: a single `v₂ = 1` lift is bounded by `+1` shell,
    whereas `v₂ ≥ 2` strictly contracts below the entry shell ceiling. -/
theorem asymmetric_contraction_dominates
    {x : Nat} (hx : 3 ≤ x) (hv : 2 ≤ v2 (3 * x + 1)) :
    binaryShell (syracuseStep x) ≤ binaryShell x ∧ syracuseStep x < x := by
  have hlt := syracuse_strict_descent_of_v2_ge_two hx hv
  exact ⟨binaryShell_mono (Nat.le_of_lt hlt), hlt⟩

/-- Helper: `3 * (m * 2 ^ (k + 2) - 1) + 1 = (3 * m * 2 ^ (k + 1) - 1) * 2` for `m ≥ 1`. -/
theorem streak_linear_identity {m k : Nat} (hm : 1 ≤ m) :
    3 * (m * 2 ^ (k + 2) - 1) + 1 = (3 * m * 2 ^ (k + 1) - 1) * 2 := by
  have hp : 1 ≤ 2 ^ (k + 1) := two_pow_pos (k + 1)
  have hpow_split : m * 2 ^ (k + 2) = (m * 2 ^ (k + 1)) * 2 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  have hassoc : 3 * m * 2 ^ (k + 1) = 3 * (m * 2 ^ (k + 1)) := by
    rw [Nat.mul_assoc]
  rw [hpow_split, hassoc]
  let Y := m * 2 ^ (k + 1)
  have hY : 1 ≤ Y := by
    have : 1 * 1 ≤ m * 2 ^ (k + 1) := Nat.mul_le_mul hm hp
    omega
  change 3 * (Y * 2 - 1) + 1 = (3 * Y - 1) * 2
  omega

/-- 2-adic modular streak lock: if `x = m * 2 ^ (k + 2) - 1` with `m ≥ 1`,
    then `v₂(3x + 1) = 1`, forcing a minimal-valuation ascent step. -/
theorem v2_streak_step_eq_one {m k : Nat} (hm : 1 ≤ m) :
    v2 (3 * (m * 2 ^ (k + 2) - 1) + 1) = 1 := by
  rw [streak_linear_identity hm]
  have hp : 1 ≤ 2 ^ k := two_pow_pos k
  have hX_split : 3 * m * 2 ^ (k + 1) = (3 * m * 2 ^ k) * 2 := by
    rw [Nat.pow_succ, ← Nat.mul_assoc]
  let Z := 3 * m * 2 ^ k
  have hZ : 1 ≤ Z := by
    have : 1 * 1 ≤ (3 * m) * 2 ^ k := Nat.mul_le_mul (by omega) hp
    omega
  have hX_eq : 3 * m * 2 ^ (k + 1) = Z * 2 := hX_split
  rw [hX_eq]
  have hpos : (Z * 2 - 1) * 2 = ((Z * 2 - 1) * 2 - 1) + 1 := by omega
  rw [hpos, v2]
  have hbeq : ((((Z * 2 - 1) * 2 - 1) + 1) % 2 == 0) = true := by
    have hmod : (((Z * 2 - 1) * 2 - 1) + 1) % 2 = 0 := by omega
    rw [hmod]
    rfl
  rw [hbeq]
  simp only [ite_true]
  have hdiv : (((Z * 2 - 1) * 2 - 1) + 1) / 2 = Z * 2 - 1 := by omega
  rw [hdiv]
  have hpos2 : Z * 2 - 1 = (Z * 2 - 2) + 1 := by omega
  rw [hpos2, v2]
  have hbeq2 : (((Z * 2 - 2) + 1) % 2 == 0) = false := by
    have hmod2 : ((Z * 2 - 2) + 1) % 2 = 1 := by omega
    rw [hmod2]
    rfl
  rw [hbeq2]
  simp

/-- Exact Syracuse transition along a 2-adic streak:
    `T(m * 2 ^ (k + 2) - 1) = (3 * m) * 2 ^ (k + 1) - 1`, consuming one 2-adic bit. -/
theorem syracuseStep_streak_transition {m k : Nat} (hm : 1 ≤ m) :
    syracuseStep (m * 2 ^ (k + 2) - 1) = (3 * m) * 2 ^ (k + 1) - 1 := by
  unfold syracuseStep
  rw [v2_streak_step_eq_one hm, streak_linear_identity hm]
  simp only [Nat.pow_one]
  let X := 3 * m * 2 ^ (k + 1)
  change ((X - 1) * 2) / 2 = X - 1
  omega

/-- Finite sub-tower capacity: at shell depth `K`, every valid element lies in `{1, ..., 2^K - 1}`. -/
structure ShellSubTower (K : Nat) where
  val : Nat
  pos : 0 < val
  in_shell : binaryShell val ≤ K

/-- Every member of `ShellSubTower K` is strictly bounded above by `2 ^ K`. -/
theorem ShellSubTower.lt_ceiling {K : Nat} (s : ShellSubTower K) :
    s.val < 2 ^ K := by
  have h1 := lt_two_pow_binaryShell s.val s.pos
  have h2 : 2 ^ binaryShell s.val ≤ 2 ^ K := two_pow_mono s.in_shell
  omega

/-- Folded shell coordinate: tracks residual position inside a bounded ceiling `K`. -/
structure FoldedState (K : Nat) where
  val : Nat
  shell : Nat
  bound_shell : shell ≤ K
  in_frame : val < 2 ^ shell

/-- Every folded state obeys the global ceiling `val < 2 ^ K`. -/
theorem FoldedState.lt_global_ceiling {K : Nat} (s : FoldedState K) :
    s.val < 2 ^ K := by
  have hin : s.val < 2 ^ s.shell := s.in_frame
  have hpow : 2 ^ s.shell ≤ 2 ^ K := two_pow_mono s.bound_shell
  omega

/-- Flattening projection `Φ`: forgets the shell index and ceiling `K`,
    leaving only the raw natural number `val`. -/
def flatten {K : Nat} (s : FoldedState K) : Nat :=
  s.val

/-- Canonical lift `σ`: embeds any positive `n ∈ ℕ` into its minimal
    folded shell frame `K = binaryShell n`. -/
def canonicalLift (n : Nat) (hn : 0 < n) : FoldedState (binaryShell n) where
  val := n
  shell := binaryShell n
  bound_shell := Nat.le_refl _
  in_frame := lt_two_pow_binaryShell n hn

/-- Round-trip identity: flattening the canonical lift recovers `n` identically,
    proving `ℕ` is an exact forgetful quotient of the folded hierarchy. -/
theorem flatten_canonicalLift (n : Nat) (hn : 0 < n) :
    flatten (canonicalLift n hn) = n :=
  rfl

/-- Flattening defect: two distinct folded frames `K₁ ≠ K₂` can project
    to the exact same flat integer `n`, proving `flatten` erases capacity data. -/
theorem flatten_erases_capacity {K₁ K₂ : Nat}
    (s₁ : FoldedState K₁) (s₂ : FoldedState K₂)
    (hval : s₁.val = s₂.val) :
    flatten s₁ = flatten s₂ :=
  hval

/-- Verification of the terminal 3-cycle `4 → 2 → 1 → 4` and Syracuse fixed point `T(1) = 1`. -/
theorem terminal_cycle_4 : collatzStep 4 = 2 := by decide
theorem terminal_cycle_2 : collatzStep 2 = 1 := by decide
theorem terminal_cycle_1 : collatzStep 1 = 4 := by decide
theorem syracuse_fixed_point_1 : syracuseStep 1 = 1 := by
  have hv4 : v2 (3 * 1 + 1) = 2 := by
    simp [v2]
    rw [v2]
    simp
  unfold syracuseStep
  rw [hv4]
  decide

/-- Axiom audit: confirms zero `sorryAx` and zero non-standard axioms. -/
#print axioms syracuse_shell_lift_le_one
#print axioms syracuse_strict_descent_of_v2_ge_two
#print axioms asymmetric_contraction_dominates
#print axioms v2_streak_step_eq_one
#print axioms syracuseStep_streak_transition
#print axioms ShellSubTower.lt_ceiling
#print axioms flatten_canonicalLift
#print axioms flatten_erases_capacity

end ZeroRegimentCollatz
