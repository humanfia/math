import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.two_adic_obstruction`

If `a` and `b` are odd but not both `1` modulo `4`, then there are no positive `g`, `N` with
`gcd(a^n + b, b^n + a) = g` for all `n ≥ N`.

The proof is the `2`-adic part of the parent argument.  Since `a` and `b` are odd, both
`a^n + b` and `b^n + a` are even for every `n`, so `g` is even.  Look at the two integers `N`
and `N + 1`: one of them is even and the other odd, and both are admissible exponents.  For odd
`x` and even `n` we have `x^n ≡ 1 (mod 4)`, while for odd `n` we have `x^n ≡ x (mod 4)`.

* If `a ≡ 1` and `b ≡ 3 (mod 4)`, at an odd exponent both `a^n + b` and `b^n + a` are `0` mod
  `4`, so `4 ∣ g`; at an even exponent `b^n + a ≡ 1 + 1 = 2 (mod 4)`, so `4 ∤ g`.
* If `a ≡ 3` and `b ≡ 1 (mod 4)`, the same with the roles of `a` and `b` exchanged.
* If `a ≡ b ≡ 3 (mod 4)`, at an even exponent both terms are `0` mod `4`, so `4 ∣ g`; at an odd
  exponent `a^n + b ≡ 3 + 3 = 2 (mod 4)`, so `4 ∤ g`.

Each case contradicts the constancy of `g`.
-/

namespace Submission.Obl.two_adic_obstruction

/-- An odd natural number is `1` or `3` modulo `4`. -/
lemma mod_four_of_odd {x : ℕ} (h : x % 2 = 1) : x % 4 = 1 ∨ x % 4 = 3 := by
  have hlt : x % 4 < 4 := Nat.mod_lt x (by norm_num)
  have h2 : x % 4 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 4)]
    exact h
  omega

/-- The square of an odd natural number is `1` modulo `4`. -/
lemma sq_modEq_one_of_odd {x : ℕ} (h : x % 2 = 1) : x ^ 2 ≡ 1 [MOD 4] := by
  obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr h
  have hh : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [hh]
  exact (Nat.ModEq.modulus_mul_add : 4 * (k * k + k) + 1 ≡ 1 [MOD 4])

/-- An odd natural number raised to an even exponent is `1` modulo `4`. -/
lemma pow_mod_four_even {x : ℕ} (h : x % 2 = 1) (n : ℕ) (hn : n % 2 = 0) :
    x ^ n % 4 = 1 := by
  have hsq : x ^ 2 ≡ 1 [MOD 4] := sq_modEq_one_of_odd h
  have hn2 : 2 * (n / 2) = n := Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hn)
  rw [← hn2, pow_mul]
  have h := hsq.pow (n / 2)
  simpa [Nat.ModEq] using h

/-- An odd natural number raised to an odd exponent is itself modulo `4`. -/
lemma pow_mod_four_odd {x : ℕ} (h : x % 2 = 1) (n : ℕ) (hn : n % 2 = 1) :
    x ^ n % 4 = x % 4 := by
  have hsq : x ^ 2 ≡ 1 [MOD 4] := sq_modEq_one_of_odd h
  have hn2 : 2 * (n / 2) + 1 = n := by
    have := Nat.div_add_mod n 2
    rw [hn] at this
    exact this
  rw [← hn2, pow_add, pow_one, pow_mul]
  have h1 : (x ^ 2) ^ (n / 2) ≡ 1 [MOD 4] := by
    have := hsq.pow (n / 2)
    simpa [Nat.ModEq] using this
  have h2 := h1.mul (Nat.ModEq.refl x)
  simpa [Nat.ModEq, Nat.mul_one] using h2

/-- If both terms of a `gcd` are `0` modulo `4`, then so is the `gcd`. -/
lemma four_dvd_of_gcd_eq {X Y G : ℕ} (hg : Nat.gcd X Y = G) (hX : X % 4 = 0) (hY : Y % 4 = 0) :
    4 ∣ G := by
  rw [← hg]
  exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hX) (Nat.dvd_of_mod_eq_zero hY)

/-- If the left term of a `gcd` is `2` modulo `4`, then the `gcd` is not a multiple of `4`. -/
lemma not_four_dvd_of_gcd_left {X Y G : ℕ} (hg : Nat.gcd X Y = G) (hX : X % 4 = 2) :
    ¬ 4 ∣ G := by
  intro h
  rw [← hg] at h
  have h0 : X % 4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans h (Nat.gcd_dvd_left X Y))
  omega

/-- If the right term of a `gcd` is `2` modulo `4`, then the `gcd` is not a multiple of `4`. -/
lemma not_four_dvd_of_gcd_right {X Y G : ℕ} (hg : Nat.gcd X Y = G) (hY : Y % 4 = 2) :
    ¬ 4 ∣ G := by
  intro h
  rw [← hg] at h
  have h0 : Y % 4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans h (Nat.gcd_dvd_right X Y))
  omega

/-- The `2`-adic obstruction, stated for the underlying natural numbers. -/
lemma key (A B G N : ℕ) (hA2 : A % 2 = 1) (hB2 : B % 2 = 1)
    (h4 : ¬ (A % 4 = 1 ∧ B % 4 = 1))
    (H : ∀ n : ℕ, N ≤ n → Nat.gcd (A ^ n + B) (B ^ n + A) = G) : False := by
  have hA4 := mod_four_of_odd hA2
  have hB4 := mod_four_of_odd hB2
  have hN : Nat.gcd (A ^ N + B) (B ^ N + A) = G := H N le_rfl
  have hNs : Nat.gcd (A ^ (N + 1) + B) (B ^ (N + 1) + A) = G := H (N + 1) (Nat.le_succ N)
  rcases hA4 with hA1 | hA3
  · rcases hB4 with hB1 | hB3
    · exact h4 ⟨hA1, hB1⟩
    · -- Case `A ≡ 1`, `B ≡ 3 (mod 4)`: odd exponents are good, even exponents are bad.
      have hOdd : ∀ n : ℕ, n % 2 = 1 → (A ^ n + B) % 4 = 0 ∧ (B ^ n + A) % 4 = 0 := by
        intro n hn
        constructor
        · rw [Nat.add_mod, pow_mod_four_odd hA2 n hn, hA1, hB3]
        · rw [Nat.add_mod, pow_mod_four_odd hB2 n hn, hB3, hA1]
      have hEven : ∀ n : ℕ, n % 2 = 0 → (B ^ n + A) % 4 = 2 := by
        intro n hn
        rw [Nat.add_mod, pow_mod_four_even hB2 n hn, hA1]
      rcases Nat.mod_two_eq_zero_or_one N with hN0 | hN1
      · have hodd : (N + 1) % 2 = 1 := by rw [Nat.add_mod, hN0]
        obtain ⟨h1, h2⟩ := hOdd (N + 1) hodd
        exact not_four_dvd_of_gcd_right hN (hEven N hN0) (four_dvd_of_gcd_eq hNs h1 h2)
      · have heven : (N + 1) % 2 = 0 := by rw [Nat.add_mod, hN1]
        obtain ⟨h1, h2⟩ := hOdd N hN1
        exact not_four_dvd_of_gcd_right hNs (hEven (N + 1) heven) (four_dvd_of_gcd_eq hN h1 h2)
  · rcases hB4 with hB1 | hB3
    · -- Case `A ≡ 3`, `B ≡ 1 (mod 4)`: odd exponents are good, even exponents are bad.
      have hOdd : ∀ n : ℕ, n % 2 = 1 → (A ^ n + B) % 4 = 0 ∧ (B ^ n + A) % 4 = 0 := by
        intro n hn
        constructor
        · rw [Nat.add_mod, pow_mod_four_odd hA2 n hn, hA3, hB1]
        · rw [Nat.add_mod, pow_mod_four_odd hB2 n hn, hB1, hA3]
      have hEven : ∀ n : ℕ, n % 2 = 0 → (A ^ n + B) % 4 = 2 := by
        intro n hn
        rw [Nat.add_mod, pow_mod_four_even hA2 n hn, hB1]
      rcases Nat.mod_two_eq_zero_or_one N with hN0 | hN1
      · have hodd : (N + 1) % 2 = 1 := by rw [Nat.add_mod, hN0]
        obtain ⟨h1, h2⟩ := hOdd (N + 1) hodd
        exact not_four_dvd_of_gcd_left hN (hEven N hN0) (four_dvd_of_gcd_eq hNs h1 h2)
      · have heven : (N + 1) % 2 = 0 := by rw [Nat.add_mod, hN1]
        obtain ⟨h1, h2⟩ := hOdd N hN1
        exact not_four_dvd_of_gcd_left hNs (hEven (N + 1) heven) (four_dvd_of_gcd_eq hN h1 h2)
    · -- Case `A ≡ B ≡ 3 (mod 4)`: even exponents are good, odd exponents are bad.
      have hEven : ∀ n : ℕ, n % 2 = 0 → (A ^ n + B) % 4 = 0 ∧ (B ^ n + A) % 4 = 0 := by
        intro n hn
        constructor
        · rw [Nat.add_mod, pow_mod_four_even hA2 n hn, hB3]
        · rw [Nat.add_mod, pow_mod_four_even hB2 n hn, hA3]
      have hOdd : ∀ n : ℕ, n % 2 = 1 → (A ^ n + B) % 4 = 2 := by
        intro n hn
        rw [Nat.add_mod, pow_mod_four_odd hA2 n hn, hA3, hB3]
      rcases Nat.mod_two_eq_zero_or_one N with hN0 | hN1
      · have hodd : (N + 1) % 2 = 1 := by rw [Nat.add_mod, hN0]
        obtain ⟨h1, h2⟩ := hEven N hN0
        exact not_four_dvd_of_gcd_left hNs (hOdd (N + 1) hodd) (four_dvd_of_gcd_eq hN h1 h2)
      · have heven : (N + 1) % 2 = 0 := by rw [Nat.add_mod, hN1]
        obtain ⟨h1, h2⟩ := hEven (N + 1) heven
        exact not_four_dvd_of_gcd_left hN (hOdd N hN1) (four_dvd_of_gcd_eq hNs h1 h2)

end Submission.Obl.two_adic_obstruction

theorem Submission.two_adic_obstruction : ∀ (a b g N : ℕ+), (a : ℕ) % 2 = 1 → (b : ℕ) % 2 = 1 → ¬ ((a : ℕ) % 4 = 1 ∧ (b : ℕ) % 4 = 1) → (∀ n : ℕ, N ≤ n → Nat.gcd (a^n + b) (b^n + a) = g) → False := by
  intro a b g N ha hb h4 H
  have H' : ∀ n : ℕ, (N : ℕ) ≤ n →
      Nat.gcd ((a : ℕ) ^ n + (b : ℕ)) ((b : ℕ) ^ n + (a : ℕ)) = (g : ℕ) := by
    intro n hn
    have h := H n hn
    simpa [PNat.pow_coe, PNat.add_coe] using h
  exact Submission.Obl.two_adic_obstruction.key (a : ℕ) (b : ℕ) (g : ℕ) (N : ℕ) ha hb h4 H'
