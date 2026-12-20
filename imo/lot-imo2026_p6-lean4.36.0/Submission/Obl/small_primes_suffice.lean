import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.small_primes_suffice`

If the admissible set is closed under dividing out primes larger than `a 0`, then small
primes suffice: for every admissible `b` and every term `a n` there is a prime `p ≤ a 0`
with `p ∣ b` and `p ∣ a n`.

The proof is a strong induction on `b`: either all prime factors of `b` are `≤ a 0`, in
which case a prime dividing `gcd b (a n)` works, or some prime `q > a 0` divides `b`, and
then `b / q` is admissible and smaller, so the induction hypothesis applies.

Helper declarations live in `namespace Submission.Obl.small_primes_suffice`.
-/

namespace Submission.Obl.small_primes_suffice

/-- Every term `a n` has a prime divisor `p` which also divides `a 0` (hence `p ≤ a 0`). -/
lemma exists_small_prime_dvd (a : ℕ → ℕ) (ha : IsValidSeq a) (n : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ a n := by
  have h0 : 1 < a 0 := ha.1 0
  have h0pos : 0 < a 0 := by omega
  have key : ∀ k : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ∣ a k ∧ p ∣ a 0 := by
    intro k
    cases k with
    | zero =>
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := a 0) (by omega : a 0 ≠ 1)
        exact ⟨p, hp, hpd, hpd⟩
    | succ j =>
        have hg : 1 < Nat.gcd (a (j + 1)) (a 0) := (ha.2 j).2.1 0 (Nat.zero_le j)
        obtain ⟨p, hp, hpd⟩ :=
          Nat.exists_prime_and_dvd (n := Nat.gcd (a (j + 1)) (a 0))
            (by omega : Nat.gcd (a (j + 1)) (a 0) ≠ 1)
        exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩
  obtain ⟨p, hp, hpk, hp0⟩ := key n
  exact ⟨p, hp, Nat.le_of_dvd h0pos hp0, hpk⟩

end Submission.Obl.small_primes_suffice

theorem Submission.small_primes_suffice :
    ∀ a : ℕ → ℕ, IsValidSeq a →
      (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) →
        ∀ q : ℕ, Nat.Prime q → a 0 < q → q ∣ b → ∀ n : ℕ, 1 < Nat.gcd (b / q) (a n)) →
      ∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) →
        ∀ n : ℕ, ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ b ∧ p ∣ a n := by
  intro a ha hdesc
  have step : ∀ m : ℕ,
      (∀ m' : ℕ, m' < m →
        (∀ n : ℕ, 1 < Nat.gcd m' (a n)) → ∀ n : ℕ,
          ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ m' ∧ p ∣ a n) →
      (∀ n : ℕ, 1 < Nat.gcd m (a n)) → ∀ n : ℕ,
        ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ m ∧ p ∣ a n := by
    intro m ih hb n
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      obtain ⟨p, hp, hp0, hpn⟩ :=
        Submission.Obl.small_primes_suffice.exists_small_prime_dvd a ha n
      exact ⟨p, hp, hp0, dvd_zero p, hpn⟩
    · rcases Nat.lt_or_ge m 2 with hm1 | hm2
      · have hm1' : m = 1 := by omega
        subst hm1'
        have hg : Nat.gcd 1 (a 0) = 1 := by simp
        have := hb 0
        omega
      · by_cases hall : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ a 0
        · obtain ⟨p, hp, hpd⟩ :=
            Nat.exists_prime_and_dvd (n := Nat.gcd m (a n))
              (by have := hb n; omega)
          exact ⟨p, hp, hall p hp (hpd.trans (Nat.gcd_dvd_left m (a n))),
            hpd.trans (Nat.gcd_dvd_left m (a n)),
            hpd.trans (Nat.gcd_dvd_right m (a n))⟩
        · push_neg at hall
          obtain ⟨q, hqprime, hqvd, hqgt⟩ := hall
          have hq1 : 1 < q := hqprime.one_lt
          have hbq : ∀ k : ℕ, 1 < Nat.gcd (m / q) (a k) :=
            hdesc m hb q hqprime hqgt hqvd
          have hlt : m / q < m := Nat.div_lt_self hmpos hq1
          obtain ⟨p, hp, hp0, hpbq, hpn⟩ := ih (m / q) hlt hbq n
          refine ⟨p, hp, hp0, ?_, hpn⟩
          obtain ⟨c, hc⟩ := hpbq
          exact ⟨q * c, by rw [← Nat.mul_div_cancel' hqvd, hc]; ring⟩
  have key := fun b =>
    @Nat.strong_induction_on
      (fun m : ℕ => (∀ n : ℕ, 1 < Nat.gcd m (a n)) → ∀ n : ℕ,
        ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ m ∧ p ∣ a n)
      b
      step
  exact key
