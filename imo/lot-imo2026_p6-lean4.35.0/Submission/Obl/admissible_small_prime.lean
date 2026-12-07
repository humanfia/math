import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.admissible_small_prime`

Every admissible number `d > 1` has a prime factor `p ≤ a 0`. Put `D := a 0`.

Suppose all prime factors of `d` were `> D`. Since the sequence is strictly increasing and
the gaps `a (n+1) - a n` are at most `D`, every interval `(X, X + D]` with `X ≥ D` contains
a term. Take `X := (D+1) * d`; the term in `(X, X+D]` is `X + j` with `0 < j ≤ D`. Being a
term it shares a factor `> 1` with `d`, hence a prime `p | d` divides it; but `p | d` also
divides `X = (D+1) * d`, so `p | j`, which is impossible for `0 < j ≤ D < p`.

Helper declarations live in `namespace Submission.Obl.admissible_small_prime`.
-/

namespace Submission.Obl.admissible_small_prime

/-- The terms grow at least like `a 0 + n`: `a` is strictly increasing, so each step adds
at least one. -/
lemma a0_add_le (a : ℕ → ℕ) (ha : IsValidSeq a) (n : ℕ) : a 0 + n ≤ a n := by
  have hstep : ∀ k : ℕ, a k < a (k + 1) := fun k => (ha.2 k).1
  induction n with
  | zero => simp
  | succ k ih =>
      have h := hstep k
      omega

/-- For every `X ≥ a 0` there is a term in the interval `(X, X + a 0]`: take the least term
above `X`; it is not the first one, its predecessor is `≤ X`, and the gap is bounded by
`a 0`. -/
lemma exists_term_in_interval (a : ℕ → ℕ) (ha : IsValidSeq a)
    (hgap : ∀ n : ℕ, a (n + 1) ≤ a n + a 0) :
    ∀ X : ℕ, a 0 ≤ X → ∃ n : ℕ, X < a n ∧ a n ≤ X + a 0 := by
  intro X hX
  have hex : ∃ n : ℕ, X < a n := by
    refine ⟨X + 1, ?_⟩
    have h := a0_add_le a ha (X + 1)
    omega
  have hspec : X < a (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ k : ℕ, k < Nat.find hex → a k ≤ X := by
    intro k hk
    by_contra h
    exact Nat.find_min hex hk (Nat.lt_of_not_le h)
  have hfind0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hspec
    omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨Nat.find hex, hspec, ?_⟩
  have hklt : k < Nat.find hex := by omega
  have hle : a k ≤ X := hmin k hklt
  have hg := hgap k
  rw [hk]
  omega

end Submission.Obl.admissible_small_prime

theorem Submission.admissible_small_prime :
    ∀ a : ℕ → ℕ, IsValidSeq a → (∀ n : ℕ, a (n + 1) ≤ a n + a 0) →
      ∀ d : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → 1 < d →
        ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d := by
  intro a ha hgap d hd hd1
  by_contra hcon
  -- Under the contrary assumption every prime factor of `d` exceeds `a 0`.
  have hall : ∀ p : ℕ, Nat.Prime p → p ∣ d → a 0 < p := by
    intro p hp hpd
    by_contra hle
    exact hcon ⟨p, hp, Nat.le_of_not_lt hle, hpd⟩
  -- A term in `((a 0 + 1) * d, (a 0 + 1) * d + a 0]`.
  obtain ⟨m, hmgt, hmle⟩ :=
    Submission.Obl.admissible_small_prime.exists_term_in_interval a ha hgap
      ((a 0 + 1) * d) (by
        have h1 : 1 ≤ d := by omega
        have h2 : (a 0 + 1) * 1 ≤ (a 0 + 1) * d := Nat.mul_le_mul_left _ h1
        rw [Nat.mul_one] at h2
        omega)
  set X : ℕ := (a 0 + 1) * d with hX
  have hjeq : a m = X + (a m - X) := by omega
  have hjpos : 0 < a m - X := by omega
  have hjle : a m - X ≤ a 0 := by omega
  -- A prime dividing the shared factor of `d` and the term `a m`.
  have hg : 1 < Nat.gcd d (a m) := hd m
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd d (a m)) (by omega)
  have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_left d (a m))
  have hpt : p ∣ a m := hpg.trans (Nat.gcd_dvd_right d (a m))
  have hpD : a 0 < p := hall p hp hpd
  have hpX : p ∣ X := by
    rw [hX]
    exact dvd_mul_of_dvd_right hpd (a 0 + 1)
  -- `p` divides both `X` and `X + (a m - X) = a m`, hence divides the small gap.
  have hpj : p ∣ a m - X := by
    rw [hjeq] at hpt
    exact (Nat.dvd_add_right hpX).mp hpt
  have hle := Nat.le_of_dvd hjpos hpj
  omega
