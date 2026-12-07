import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.arith_dichotomy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.arith_dichotomy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/arith_dichotomy/`
belong to this obligation.
-/

namespace Submission.Obl.arith_dichotomy

/-- An odd natural number at least `2` has a prime divisor different from `2`. -/
lemma exists_odd_prime_dvd_of_odd {n : ℕ} (hodd : Odd n) (hge : 2 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ n := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  refine ⟨p, hp, ?_, hpdvd⟩
  rintro rfl
  exact hodd.not_two_dvd_nat hpdvd

/-- A natural number congruent to `2` modulo `4` and at least `4` has a prime divisor
different from `2`. -/
lemma exists_odd_prime_dvd_of_mod_four_two {n : ℕ} (hmod : n % 4 = 2) (hge : 4 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ n := by
  have hdvd2 : 2 ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨m, hm⟩ := hdvd2
  have hm_ge : 2 ≤ m := by omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have hm2 : 2 ∣ m := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    obtain ⟨k, hk⟩ := hm2
    have h4 : 4 ∣ n := ⟨k, by omega⟩
    rw [Nat.dvd_iff_mod_eq_zero] at h4
    omega
  obtain ⟨p, hp, hp2, hpdvd⟩ := exists_odd_prime_dvd_of_odd hm_odd hm_ge
  exact ⟨p, hp, hp2, dvd_trans hpdvd ⟨2, by omega⟩⟩

end Submission.Obl.arith_dichotomy

theorem Submission.arith_dichotomy : ∀ (a b : ℕ+), a ≠ b → (∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ (a : ℕ) * (b : ℕ) + 1) ∨ ((a : ℕ) % 2 = 1 ∧ (b : ℕ) % 2 = 1 ∧ ¬ ((a : ℕ) % 4 = 1 ∧ (b : ℕ) % 4 = 1)) := by
  intro a b hab
  have hab' : (a : ℕ) ≠ (b : ℕ) := fun h => hab (PNat.coe_injective h)
  by_cases hodd : (a : ℕ) % 2 = 1 ∧ (b : ℕ) % 2 = 1
  · by_cases h4 : (a : ℕ) % 4 = 1 ∧ (b : ℕ) % 4 = 1
    · left
      have hmul : ((a : ℕ) * (b : ℕ)) % 4 = 1 := by
        rw [Nat.mul_mod, h4.1, h4.2]
      have hnmod : ((a : ℕ) * (b : ℕ) + 1) % 4 = 2 := by
        rw [Nat.add_mod, hmul]
      have hnge : 4 ≤ (a : ℕ) * (b : ℕ) + 1 := by
        have hne1 : (a : ℕ) * (b : ℕ) ≠ 1 := by
          intro h
          exact hab' (by rw [Nat.eq_one_of_mul_eq_one_right h,
            Nat.eq_one_of_mul_eq_one_left h])
        omega
      exact Submission.Obl.arith_dichotomy.exists_odd_prime_dvd_of_mod_four_two hnmod hnge
    · exact Or.inr ⟨hodd.1, hodd.2, h4⟩
  · left
    have hprod_even : Even ((a : ℕ) * (b : ℕ)) := by
      rw [Nat.even_iff, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with ha | ha
      · rw [ha, Nat.zero_mul, Nat.zero_mod]
      · rcases Nat.mod_two_eq_zero_or_one (b : ℕ) with hb | hb
        · rw [hb, Nat.mul_zero, Nat.zero_mod]
        · exact absurd ⟨ha, hb⟩ hodd
    have hodd1 : Odd ((a : ℕ) * (b : ℕ) + 1) := hprod_even.add_one
    have hge : 2 ≤ (a : ℕ) * (b : ℕ) + 1 := by
      have hpos : 0 < (a : ℕ) * (b : ℕ) := Nat.mul_pos a.pos b.pos
      omega
    exact Submission.Obl.arith_dichotomy.exists_odd_prime_dvd_of_odd hodd1 hge
