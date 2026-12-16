/-
  collatz/ZeroRegimentCylinder.lean
  Paper 05: M-step affine expansion, 2-adic cylinders, streak fuel depletion,
  shell-coupled Lyapunov potential, and 2-adic address lock.
  Zero-dependency Lean 4 (v4.14.0), no sorry, no Mathlib.
-/

import collatz.ZeroRegimentCollatz

namespace ZeroRegimentCylinder

open ZeroRegimentCollatz

/-- Shift identity for iterated Syracuse trajectories:
    `syracuseOrbit x (M + 1) = syracuseOrbit (syracuseStep x) M`. -/
theorem syracuseOrbit_succ_eq : ∀ (M x : Nat),
    syracuseOrbit x (M + 1) = syracuseOrbit (syracuseStep x) M
  | 0, _ => rfl
  | M + 1, x => by
    unfold syracuseOrbit
    rw [syracuseOrbit_succ_eq M x]

/-- Exact 2-adic streak fuel: `streakFuel(x) = v₂(x + 1)` counts trailing binary 1-bits. -/
def streakFuel (x : Nat) : Nat :=
  v2 (x + 1)

/-- Fuel depletion shift: along every streak state `x = m * 2 ^ (k + 2) - 1` (`m ≥ 1`),
    `T(x) + 1 = (3 * m) * 2 ^ (k + 1)`, reducing the 2-adic factor by one binary order. -/
theorem streak_fuel_shift {m k : Nat} (hm : 1 ≤ m) :
    syracuseStep (m * 2 ^ (k + 2) - 1) + 1 = (3 * m) * 2 ^ (k + 1) := by
  rw [syracuseStep_streak_transition hm]
  have hp : 1 ≤ 2 ^ (k + 1) := two_pow_pos (k + 1)
  have hsub : 1 ≤ (3 * m) * 2 ^ (k + 1) := by
    have : 1 * 1 ≤ (3 * m) * 2 ^ (k + 1) := Nat.mul_le_mul (by omega) hp
    omega
  omega

/-- Shell-coupled Lyapunov potential: `V_{α, β}(x) = α * binaryShell x + β * streakFuel x`. -/
def shellPotential (α β x : Nat) : Nat :=
  α * binaryShell x + β * streakFuel x

/-- Strict potential descent along every `v₂ = 1` streak step whenever `β ≥ α + 1`
    and fuel drops by 1 (`streakFuel (syracuseStep x) + 1 = streakFuel x`). -/
theorem shellPotential_streak_descent
    {α β x : Nat}
    (hx : 1 ≤ x) (hodd : x % 2 = 1)
    (hweight : α + 1 ≤ β)
    (hfuel : streakFuel (syracuseStep x) + 1 = streakFuel x) :
    shellPotential α β (syracuseStep x) + (β - α) ≤ shellPotential α β x := by
  unfold shellPotential
  have hshell : binaryShell (syracuseStep x) ≤ binaryShell x + 1 :=
    syracuse_shell_lift_le_one hx hodd
  have h1 : α * binaryShell (syracuseStep x) ≤ α * (binaryShell x + 1) :=
    Nat.mul_le_mul_left α hshell
  have h2 : β * (streakFuel (syracuseStep x) + 1) = β * streakFuel x := by
    rw [hfuel]
  rw [Nat.mul_add, Nat.mul_one] at h1 h2
  omega

/-- Cumulative halving sum `A_M(x) = ∑_{j < M} v₂(3 T^j(x) + 1)` over `M` Syracuse steps. -/
def halvingSum : Nat → Nat → Nat
  | _, 0 => 0
  | x, M + 1 => v2 (3 * x + 1) + halvingSum (syracuseStep x) M

/-- Affine offset accumulator `C_M(x)` satisfying `2^{A_M(x)} T^M(x) = 3^M x + C_M(x)`. -/
def affineOffset : Nat → Nat → Nat
  | _, 0 => 0
  | x, M + 1 => 3 ^ M + 2 ^ v2 (3 * x + 1) * affineOffset (syracuseStep x) M

/-- Exact single-step clearing identity: `2 ^ v₂(3x + 1) * syracuseStep x = 3 * x + 1`
    when `2 ^ v₂(3x + 1)` divides `3x + 1`. -/
theorem pow_v2_mul_syracuseStep {x : Nat} (hdiv : 2 ^ v2 (3 * x + 1) ∣ (3 * x + 1)) :
    2 ^ v2 (3 * x + 1) * syracuseStep x = 3 * x + 1 := by
  unfold syracuseStep
  exact Nat.mul_div_cancel' hdiv

/-- Exact M-step Syracuse expansion identity (Paper 05, Theorem 2.2):
    `2 ^ halvingSum x M * syracuseOrbit x M = 3 ^ M * x + affineOffset x M`. -/
theorem syracuseOrbit_linear_expansion : ∀ (M x : Nat),
    (∀ j : Nat, j < M → 2 ^ v2 (3 * syracuseOrbit x j + 1) ∣ (3 * syracuseOrbit x j + 1)) →
    2 ^ halvingSum x M * syracuseOrbit x M = 3 ^ M * x + affineOffset x M
  | 0, x, _ => by
    simp [halvingSum, syracuseOrbit, affineOffset]
  | M + 1, x, hdiv => by
    have h0 : 2 ^ v2 (3 * x + 1) ∣ (3 * x + 1) := hdiv 0 (by omega)
    have htail : ∀ j : Nat, j < M →
        2 ^ v2 (3 * syracuseOrbit (syracuseStep x) j + 1) ∣
          (3 * syracuseOrbit (syracuseStep x) j + 1) := by
      intro j hj
      have hstep := hdiv (j + 1) (by omega)
      rw [syracuseOrbit_succ_eq] at hstep
      exact hstep
    have ih := syracuseOrbit_linear_expansion M (syracuseStep x) htail
    rw [syracuseOrbit_succ_eq]
    unfold halvingSum affineOffset
    rw [Nat.pow_add, Nat.mul_assoc, ih]
    have hstep0 := pow_v2_mul_syracuseStep h0
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ v2 (3 * x + 1)) (3 ^ M),
        Nat.mul_assoc (3 ^ M), hstep0]
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ M) 3, Nat.mul_assoc 3 (3 ^ M) x, Nat.mul_add]
    -- `omega` sees `3 ^ M * (3 * x)` and `3 * (3 ^ M * x)` as distinct atoms.
    -- Supply the commutativity identity so omega can close the linear step.
    have hmul : 3 ^ M * (3 * x) = 3 * (3 ^ M * x) := Nat.mul_left_comm _ _ _
    rw [hmul]
    omega

/-- Multi-step contraction criterion (Paper 05, Theorem 2.3):
    whenever `3 ^ M * x + affineOffset x M < 2 ^ halvingSum x M * x`,
    the M-th iterate contracts strictly (`syracuseOrbit x M < x`). -/
theorem syracuseOrbit_contraction_of_expansion
    {M x : Nat}
    (hexp : 2 ^ halvingSum x M * syracuseOrbit x M = 3 ^ M * x + affineOffset x M)
    (hbound : 3 ^ M * x + affineOffset x M < 2 ^ halvingSum x M * x) :
    syracuseOrbit x M < x := by
  have hlt : 2 ^ halvingSum x M * syracuseOrbit x M < 2 ^ halvingSum x M * x := by
    rw [hexp]
    exact hbound
  cases Nat.lt_or_ge (syracuseOrbit x M) x with
  | inl hlt_x => exact hlt_x
  | inr hge_x =>
    have hmul : 2 ^ halvingSum x M * x ≤ 2 ^ halvingSum x M * syracuseOrbit x M :=
      Nat.mul_le_mul_left (2 ^ halvingSum x M) hge_x
    omega

/-- 2-adic address lock (Paper 05, Theorem 5.2): if `2 ^ a * T(x) = 3 * x + 1`
    and `2 ^ r ∣ (T(x) + 1)`, then `2 ^ (a + r) ∣ (3 * x + 1 + 2 ^ a)`. -/
theorem fuel_regeneration_address_lock
    {x a r : Nat}
    (hstep : 2 ^ a * syracuseStep x = 3 * x + 1)
    (hfuel : 2 ^ r ∣ (syracuseStep x + 1)) :
    2 ^ (a + r) ∣ (3 * x + 1 + 2 ^ a) := by
  rcases hfuel with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [Nat.pow_add, Nat.mul_assoc, ← hu, Nat.mul_add, Nat.mul_one, hstep]

/- Axiom audit -/
#print axioms syracuseOrbit_succ_eq
#print axioms streak_fuel_shift
#print axioms shellPotential_streak_descent
#print axioms syracuseOrbit_linear_expansion
#print axioms syracuseOrbit_contraction_of_expansion
#print axioms fuel_regeneration_address_lock

end ZeroRegimentCylinder
