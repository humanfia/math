import Mathlib
import ChallengeDeps
import Submission.Obl.periodic_implies_main
set_option linter.unusedVariables false

/-!
# `Submission.term_meets_c`

Every term shares a factor `> 1` with the atom `c`: choose a prime `l > a n`; then `c * l` is
an admissible number above `a 0`, hence a term, and `a n` meets it, so `a n` shares a prime
with `c` since `l` does not divide `a n`.

Every term is divisible by `q` or meets `d / q` (and similarly `e / q`), because every term
meets the term `d = q * (d / q)`; in fact this is the structural hypothesis (A1) applied to
the (admissible) term `a n`.
-/

namespace Submission.Obl.term_meets_c

open Submission.Obl.periodic_implies_main

/-- An admissible number multiplied by any number is still admissible. -/
lemma adm_mul {a : ℕ → ℕ} (ha : IsValidSeq a) {c k : ℕ} (hc : Adm a c) :
    Adm a (c * k) := by
  intro m
  have hdvd : Nat.gcd c (a m) ∣ Nat.gcd (c * k) (a m) :=
    Nat.gcd_dvd_gcd_mul_right_left c (a m) k
  have hpos : 0 < Nat.gcd (c * k) (a m) :=
    Nat.gcd_pos_of_pos_right (c * k) (by have := ha.1 m; omega)
  exact lt_of_lt_of_le (hc m) (Nat.le_of_dvd hpos hdvd)

/-- If `c` is admissible and every admissible number above `a 0` is a term, then every term
shares a factor `> 1` with `c`. -/
lemma term_meets_of_adm {a : ℕ → ℕ} (ha : IsValidSeq a)
    (hH : ∀ b : ℕ, Adm a b → a 0 < b → ∃ m : ℕ, b = a m)
    {c : ℕ} (hc : Adm a c) : ∀ n : ℕ, 1 < Nat.gcd (a n) c := by
  intro n
  rcases eq_or_ne c 0 with hc0 | hc0
  · rw [hc0, Nat.gcd_zero_right]
    exact ha.1 n
  · -- pick a prime `l > a n`
    obtain ⟨l, hl_ge, hl_prime⟩ := Nat.exists_infinite_primes (a n + 1)
    have han_lt_l : a n < l := hl_ge
    have han_le : a 0 ≤ a n := (a_strictMono ha).monotone (Nat.zero_le n)
    have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
    -- `c * l` is admissible and above `a 0`, hence a term
    have hbig : a 0 < c * l := by nlinarith
    obtain ⟨m, hm⟩ := hH (c * l) (adm_mul ha hc) hbig
    -- terms meet each other
    have hterm : 1 < Nat.gcd (a n) (a m) := adm_term ha n m
    rw [← hm] at hterm
    -- extract a prime `p` dividing `gcd (a n) (c * l)`
    obtain ⟨p, hp, hpdvd⟩ :=
      Nat.exists_prime_and_dvd (by omega : Nat.gcd (a n) (c * l) ≠ 1)
    have hpa : p ∣ a n := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpcl : p ∣ c * l := hpdvd.trans (Nat.gcd_dvd_right _ _)
    rcases hp.dvd_mul.mp hpcl with hpc | hpl
    · -- `p` divides both `a n` and `c`
      have hpg : p ∣ Nat.gcd (a n) c := Nat.dvd_gcd hpa hpc
      have hpos : 0 < Nat.gcd (a n) c := Nat.gcd_pos_of_pos_right (a n) hcpos
      have hle := Nat.le_of_dvd hpos hpg
      have h2 := hp.two_le
      omega
    · -- `p = l` would divide `a n`, impossible since `l > a n`
      have hpeq : p = l := (Nat.prime_dvd_prime_iff_eq hp hl_prime).mp hpl
      rw [hpeq] at hpa
      have hle : l ≤ a n := Nat.le_of_dvd (by have := ha.1 n; omega) hpa
      omega

end Submission.Obl.term_meets_c

open Submission.Obl.term_meets_c Submission.Obl.periodic_implies_main in
theorem Submission.term_meets_c : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ n : ℕ, a (n + 1) ≤ a n + a 0) → (∀ d : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → 1 < d → ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d) → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → a 0 < b → ∃ m : ℕ, b = a m) → ∀ d e q : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → (∀ f : ℕ, f ∣ d → f ≠ d → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → (∀ n : ℕ, 1 < Nat.gcd e (a n)) → (∀ f : ℕ, f ∣ e → f ≠ e → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → d ≠ e → Nat.Prime q → a 0 < q → q ∣ d → q ∣ e → (∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ e → p = q) → (∀ u : ℕ, (∀ n : ℕ, 1 < Nat.gcd u (a n)) → ¬ q ∣ u → 1 < Nat.gcd u (d / q) ∧ 1 < Nat.gcd u (e / q)) → (∀ X : ℕ, a 0 ≤ X → ∃ n : ℕ, X < a n ∧ a n ≤ X + 2 * (a 0) ∧ ¬ q ∣ a n) → (∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d / q) → ∀ T c : ℕ, 1 < T → (∀ n : ℕ, 1 < Nat.gcd T (a n)) → q ∣ T → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → 1 < b → b < T → ¬ q ∣ b) → (∀ n : ℕ, 1 < Nat.gcd c (a n)) → (∀ f : ℕ, f ∣ c → f ≠ c → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → ¬ q ∣ c → T = q * c → (∀ n : ℕ, 1 < Nat.gcd (a n) c) ∧ (∀ n : ℕ, q ∣ a n ∨ 1 < Nat.gcd (a n) (d / q)) ∧ (∀ n : ℕ, q ∣ a n ∨ 1 < Nat.gcd (a n) (e / q)) := by
  intro a ha hgap hsmall hH d e q hd_adm hd_atom he_adm he_atom hde hq hqgt hqd hqe huniq
    hA1 hA2 hA3 T c hT hTadm hqT hTleast hc_adm hc_atom hc_q hTc
  refine ⟨?_, ?_, ?_⟩
  · exact term_meets_of_adm ha hH hc_adm
  · intro n
    by_cases h : q ∣ a n
    · exact Or.inl h
    · exact Or.inr (hA1 (a n) (adm_term ha n) h).1
  · intro n
    by_cases h : q ∣ a n
    · exact Or.inl h
    · exact Or.inr (hA1 (a n) (adm_term ha n) h).2
