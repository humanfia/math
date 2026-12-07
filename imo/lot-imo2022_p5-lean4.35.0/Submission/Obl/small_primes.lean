import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.small_primes`

For `p = 2` and `p = 3` the characterization
`(a,b,p) ∈ {(2,2,2),(3,4,3)} ↔ a^p = b! + p`
holds for every positive `a` and `b`.

* `p = 2`: `4 ∣ b!` for `b ≥ 4`, so `b! + 2 ≡ 2 (mod 4)` is never a square;
  the remaining `b ≤ 3` are checked directly.
* `p = 3`: `9 ∣ b!` for `b ≥ 6`, so `a^3 = b! + 3` forces `3 ∣ a` and then
  `9 ∣ 1`, a contradiction; the remaining `b ≤ 5` are checked directly.
-/

namespace Submission.Obl.small_primes

/-- `4` divides `n!` as soon as `4 ≤ n`. -/
theorem four_dvd_factorial {n : ℕ} (hn : 4 ≤ n) : 4 ∣ Nat.factorial n :=
  Nat.dvd_factorial (by norm_num) hn

/-- `9` divides `n!` as soon as `6 ≤ n`. -/
theorem nine_dvd_factorial {n : ℕ} (hn : 6 ≤ n) : 9 ∣ Nat.factorial n := by
  have h1 : 9 ∣ Nat.factorial 6 := by norm_num [Nat.factorial]
  exact dvd_trans h1 (Nat.factorial_dvd_factorial hn)

/-- The only positive solution of `a^2 = b! + 2` is `a = 2`, `b = 2`. -/
theorem sq_eq_factorial_add_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 = Nat.factorial b + 2) : a = 2 ∧ b = 2 := by
  rcases Nat.lt_or_ge b 4 with hbsmall | hbbig
  · -- `b ≤ 3`: bound `a` and check the finitely many cases.
    have hb3 : b ≤ 3 := by omega
    have hfa : Nat.factorial b ≤ 6 := by
      have hle := Nat.factorial_le hb3
      norm_num at hle ⊢
      exact hle
    have ha2 : a ≤ 2 := by
      by_contra hcon
      have h3 : 3 ≤ a := by omega
      have hp : 3 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h3 2
      norm_num at hp
      omega
    interval_cases a <;> interval_cases b <;> simp_all [Nat.factorial]
  · -- `b ≥ 4`: `b!` is divisible by `4`, so `b! + 2 ≡ 2 (mod 4)`, not a square.
    exfalso
    have hdvd4 : 4 ∣ Nat.factorial b := four_dvd_factorial hbbig
    have hdvd2 : 2 ∣ Nat.factorial b := Nat.dvd_factorial (by norm_num) (by omega)
    have h2 : 2 ∣ a ^ 2 := by
      rw [h]
      exact Nat.dvd_add hdvd2 (by norm_num)
    have ha2 : 2 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    obtain ⟨c, rfl⟩ := ha2
    obtain ⟨k, hk⟩ := hdvd4
    rw [hk] at h
    ring_nf at h
    omega

/-- The only positive solution of `a^3 = b! + 3` is `a = 3`, `b = 4`. -/
theorem cube_eq_factorial_add_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 3 = Nat.factorial b + 3) : a = 3 ∧ b = 4 := by
  rcases Nat.lt_or_ge b 6 with hbsmall | hbbig
  · -- `b ≤ 5`: bound `a` and check the finitely many cases.
    have hb5 : b ≤ 5 := by omega
    have hfa : Nat.factorial b ≤ 120 := by
      have hle := Nat.factorial_le hb5
      norm_num at hle ⊢
      exact hle
    have ha4 : a ≤ 4 := by
      by_contra hcon
      have h5 : 5 ≤ a := by omega
      have hp : 5 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left h5 3
      norm_num at hp
      omega
    interval_cases a <;> interval_cases b <;> simp_all [Nat.factorial]
  · -- `b ≥ 6`: `9 ∣ b!`, and `a^3 = 9k + 3` forces the impossible `9 ∣ 3`.
    exfalso
    have hdvd9 : 9 ∣ Nat.factorial b := nine_dvd_factorial hbbig
    have hdvd3 : 3 ∣ a ^ 3 := by
      obtain ⟨k, hk⟩ := hdvd9
      rw [h, hk]
      exact ⟨3 * k + 1, by ring⟩
    have ha3 : 3 ∣ a := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd3
    obtain ⟨c, rfl⟩ := ha3
    obtain ⟨k, hk⟩ := hdvd9
    rw [hk] at h
    ring_nf at h
    omega

end Submission.Obl.small_primes

theorem Submission.small_primes : ∀ a b : ℕ, 0 < a → 0 < b → ((⟨a, b, 2⟩ ∈ Imo2022P5.solution_set ↔ a ^ 2 = Nat.factorial b + 2) ∧ (⟨a, b, 3⟩ ∈ Imo2022P5.solution_set ↔ a ^ 3 = Nat.factorial b + 3)) := by
  intro a b ha hb
  constructor
  · rw [show (⟨a, b, 2⟩ ∈ Imo2022P5.solution_set ↔ a = 2 ∧ b = 2) by
      simp [Imo2022P5.solution_set]]
    constructor
    · rintro ⟨rfl, rfl⟩
      norm_num [Nat.factorial]
    · exact Submission.Obl.small_primes.sq_eq_factorial_add_two ha hb
  · rw [show (⟨a, b, 3⟩ ∈ Imo2022P5.solution_set ↔ a = 3 ∧ b = 4) by
      simp [Imo2022P5.solution_set]]
    constructor
    · rintro ⟨rfl, rfl⟩
      norm_num [Nat.factorial]
    · exact Submission.Obl.small_primes.cube_eq_factorial_add_three ha hb
