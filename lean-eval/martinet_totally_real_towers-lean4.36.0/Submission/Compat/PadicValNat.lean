import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# `padicValNat` lemmas in their pre-v4.36 form

Mathlib v4.36 restated these lemmas in terms of `multiplicity`; this file keeps the
`padicValNat` statements used by this submission.
-/

set_option autoImplicit false

namespace Submission.Compat

open Nat

theorem padicValNat_eq_zero_of_not_dvd {p n : ℕ} (h : ¬p ∣ n) : padicValNat p n = 0 := by
  rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h

theorem padicValNat_mul {p a b : ℕ} [hp : Fact p.Prime] :
    a ≠ 0 → b ≠ 0 → padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  intro ha hb
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha hb

theorem padicValNat_prime_pow {p : ℕ} [hp : Fact p.Prime] (n : ℕ) : padicValNat p (p ^ n) = n := by
  rw [Nat.padicValNat_def]; exact Nat.multiplicity_prime_pow n

theorem padicValNat_factorial_le (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p n.factorial ≤ n := by
  rw [Nat.padicValNat_def]; exact multiplicity_factorial_le p n

theorem padicValNat_factorial_lt_of_ne_zero (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    padicValNat p n.factorial < n := by
  rw [Nat.padicValNat_def]; exact multiplicity_factorial_lt_of_ne_zero p hn

theorem pow_succ_padicValNat_not_dvd {p n : ℕ} [hp : Fact p.Prime] (hn : n ≠ 0) :
    ¬p ^ (padicValNat p n + 1) ∣ n := by
  rw [Nat.padicValNat_def]; exact pow_succ_multiplicity_not_dvd hn

theorem pow_padicValNat_dvd {p n : ℕ} : p ^ padicValNat p n ∣ n := by
  rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p n

theorem padicValNat_le_nat_log {p : ℕ} (n : ℕ) : padicValNat p n ≤ Nat.log p n := by
  rw [Nat.padicValNat_def]; exact multiplicity_le_nat_log n

theorem prod_pow_prime_padicValNat (n : ℕ) (hn : n ≠ 0) (m : ℕ) (pr : n < m) :
    ∏ p ∈ Finset.range m with p.Prime, p ^ padicValNat p n = n := by
  simp only [Nat.padicValNat_def]; exact Nat.prod_pow_prime_multiplicity n hn m pr

end Submission.Compat
