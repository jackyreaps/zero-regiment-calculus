/-
  collatz/ZeroRegimentShellLine.lean
  Hardened Shell-Indexed Line (Fin-Bounded) & Kernel-Enforced Closure
  Zero-Dependency Lean 4 (v4.14.0), Init-only
  Author: James Dean (JackyReaps)
-/

import ZeroRegimentEnforced1D

namespace ZeroRegimentShellLine

open ZeroRegimentEnforced1D

structure ShellNat (k : Nat) where
  offset : Fin (2 ^ k)
  pos    : 1 ≤ offset.val

def ShellNat.val {k : Nat} (s : ShellNat k) : Nat := s.offset.val

def activeShell (n : Nat) : Nat := n.log2 + 1

theorem lt_two_pow_activeShell (n : Nat) (_hn : 1 ≤ n) :
    n < 2 ^ (activeShell n) := by
  unfold activeShell
  exact Nat.lt_log2_self

def embedTight (n : Nat) (hn : 1 ≤ n) : ShellNat (activeShell n) where
  offset := ⟨n, lt_two_pow_activeShell n hn⟩
  pos    := hn

theorem shell_pos_of_ShellNat {k : Nat} (s : ShellNat k) : 1 ≤ k := by
  have h1 : 1 ≤ s.offset.val := s.pos
  have h2 : s.offset.val < 2 ^ k := s.offset.isLt
  have h3 : 1 < 2 ^ k := Nat.lt_of_le_of_lt h1 h2
  match k with
  | 0 =>
    change 1 < 1 at h3
    exact absurd h3 (Nat.lt_irrefl 1)
  | k + 1 =>
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem one_lt_two_pow_of_shell {k : Nat} (s : ShellNat k) : 1 < 2 ^ k := by
  have h1 : 1 ≤ s.offset.val := s.pos
  have h2 : s.offset.val < 2 ^ k := s.offset.isLt
  exact Nat.lt_of_le_of_lt h1 h2

def stepFixedShell {k : Nat} (s : ShellNat k) (f : Nat → Nat)
    (hpos : 1 ≤ f s.val) (hbound : f s.val < 2 ^ k) : ShellNat k where
  offset := ⟨f s.val, hbound⟩
  pos    := hpos

def stepDropShell {k : Nat} (s : ShellNat (k + 1)) (f : Nat → Nat)
    (hpos : 1 ≤ f s.val) (hbound : f s.val < 2 ^ k) : ShellNat k where
  offset := ⟨f s.val, hbound⟩
  pos    := hpos

def iterFixed {k : Nat} (step : ShellNat k → ShellNat k) :
    Nat → ShellNat k → ShellNat k
  | 0,     s => s
  | m + 1, s => iterFixed step m (step s)

theorem fixedShell_reaches_one {k : Nat}
    (step : ShellNat k → ShellNat k)
    (h_descent : ∀ s : ShellNat k, 1 < s.val → (step s).val < s.val) :
    ∀ s : ShellNat k, ∃ m : Nat, (iterFixed step m s).val = 1 := by
  intro s
  generalize hm : s.val = v
  induction v using Nat.strongRecOn generalizing s with
  | ind v ih =>
    by_cases h1 : s.val = 1
    · exact ⟨0, h1⟩
    · have hpos : 1 ≤ s.val := s.pos
      have hgt : 1 < s.val := Nat.lt_of_le_of_ne hpos (Ne.symm h1)
      have hlt : (step s).val < v := by
        rw [← hm]
        exact h_descent s hgt
      obtain ⟨m, hm'⟩ := ih (step s).val hlt (step s) rfl
      exact ⟨m + 1, hm'⟩

def admissibleFixedStep {k : Nat} (f : Nat → Nat) (hf : Admissible1D f)
    (s : ShellNat k) : ShellNat k :=
  stepFixedShell s f
    (hf.contained s.val s.pos)
    (by
      by_cases h1 : s.val = 1
      · rw [h1, hf.pin_one]
        exact one_lt_two_pow_of_shell s
      · have hpos : 1 ≤ s.val := s.pos
        have hgt : 1 < s.val := Nat.lt_of_le_of_ne hpos (Ne.symm h1)
        exact Nat.lt_trans (hf.strict_drop s.val hgt) s.offset.isLt)

theorem canonicalFixedShell_unconditional (n : Nat) (hn : 1 ≤ n) :
    ∃ m : Nat,
      (iterFixed (admissibleFixedStep canonicalReduce canonicalReduce_admissible) m
        (embedTight n hn)).val = 1 := by
  apply fixedShell_reaches_one
  intro s hgt
  exact canonicalReduce_admissible.strict_drop s.val hgt

#print axioms lt_two_pow_activeShell
#print axioms shell_pos_of_ShellNat
#print axioms fixedShell_reaches_one
#print axioms canonicalFixedShell_unconditional

end ZeroRegimentShellLine