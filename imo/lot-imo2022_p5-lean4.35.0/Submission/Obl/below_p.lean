import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.below_p`

If `p ≥ 5` is prime and `b < p`, then `a ^ p ≠ b! + p`.

Proof sketch (all elementary, no p-adic analysis needed):

* `a ≥ 2`, since `a ^ p = b! + p ≥ 1 + 5 > 1`.
* `a < p`: from `b ≤ p - 1` we get `a ^ p = b! + p ≤ (p-1)! + p < p ^ p`.
* Every prime divisor `q` of `a` exceeds `b`: if `q ≤ b` then `q ∣ b!` and
  `q ∣ a ^ p = b! + p`, hence `q ∣ p` and `q = p > b`, a contradiction.
  Since `a ≥ 2` has a prime divisor, this gives `b < a`.
* But then `b! ≤ (a-1)! < a ^ (p-2)` (each factor of `(a-1)!` is `< a`, and `a-1 ≤ p-2`),
  while `p ≤ 2 ^ (p-2) ≤ a ^ (p-2)`.  Adding gives `b! + p < 2 * a ^ (p-2) ≤ a ^ p`,
  contradicting `a ^ p = b! + p`.
-/

namespace Submission.Obl.below_p

/-- For `4 ≤ p` we have `p ≤ 2 ^ (p - 2)`.  (From `Nat.mul_le_pow`: `2 * (p-2) ≤ 2^(p-2)`.) -/
lemma le_two_pow_sub_two {p : ℕ} (hp : 4 ≤ p) : p ≤ 2 ^ (p - 2) := by
  have h : 2 * (p - 2) ≤ 2 ^ (p - 2) := Nat.mul_le_pow (a := 2) (by norm_num) (p - 2)
  omega

end Submission.Obl.below_p

theorem Submission.below_p : ∀ a b p : ℕ, 0 < a → 0 < b → Nat.Prime p → 5 ≤ p → b < p → a ^ p ≠ Nat.factorial b + p := by
  intro a b p ha hb hp hp5 hbp heq
  -- (0) `a ≥ 2`
  have ha2 : 2 ≤ a := by
    by_contra h
    have ha1 : a = 1 := by omega
    subst ha1
    rw [one_pow] at heq
    have h1 : 0 < Nat.factorial b := Nat.factorial_pos b
    omega
  -- (1) `a < p`
  have hb_le : b ≤ p - 1 := by omega
  have hfac1 : Nat.factorial b ≤ Nat.factorial (p - 1) := Nat.factorial_le hb_le
  have hfac2 : Nat.factorial (p - 1) ≤ (p - 1) ^ (p - 1) := Nat.factorial_le_pow (p - 1)
  have hpow1 : (p - 1) ^ (p - 1) < p ^ (p - 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have hp_le_pow : p ≤ p ^ (p - 1) := by
    simpa using Nat.pow_le_pow_right (n := p) hp.pos (show 1 ≤ p - 1 by omega)
  have hfac_lt : Nat.factorial b + p < p ^ p := by
    calc Nat.factorial b + p
        ≤ (p - 1) ^ (p - 1) + p := Nat.add_le_add_right (hfac1.trans hfac2) p
      _ < p ^ (p - 1) + p ^ (p - 1) := Nat.add_lt_add_of_lt_of_le hpow1 hp_le_pow
      _ = 2 * p ^ (p - 1) := by ring
      _ ≤ p * p ^ (p - 1) := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ p := by
            rw [← Nat.pow_succ']
            rw [show (p - 1).succ = p by omega]
  have ha_lt_p : a < p := by
    apply (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp
    rw [heq]
    exact hfac_lt
  -- (2) every prime divisor of `a` exceeds `b`, hence `b < a`
  have hprime_gt : ∀ q : ℕ, Nat.Prime q → q ∣ a → b < q := by
    intro q hq hqa
    by_contra hle
    have hle' : q ≤ b := by omega
    have hqfact : q ∣ Nat.factorial b := Nat.dvd_factorial hq.pos hle'
    have hqpow : q ∣ a ^ p := dvd_pow hqa (by omega : p ≠ 0)
    have hqsum : q ∣ Nat.factorial b + p := by
      rwa [← heq]
    have hqsub : q ∣ (Nat.factorial b + p) - Nat.factorial b := Nat.dvd_sub hqsum hqfact
    have hqp : q ∣ p := by
      rwa [show Nat.factorial b + p - Nat.factorial b = p by omega] at hqsub
    have hqe : p = q := (hp.dvd_iff_eq hq.ne_one).mp hqp
    omega
  have hba : b < a := by
    obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    have h1 : b < q := hprime_gt q hq hqa
    have h2 : q ≤ a := Nat.le_of_dvd (by omega : 0 < a) hqa
    omega
  -- (3) final inequality
  have hbfac : Nat.factorial b ≤ Nat.factorial (a - 1) :=
    Nat.factorial_le (by omega : b ≤ a - 1)
  have h1 : Nat.factorial (a - 1) < a ^ (p - 2) := by
    have hA : Nat.factorial (a - 1) ≤ (a - 1) ^ (a - 1) := Nat.factorial_le_pow (a - 1)
    have hB : (a - 1) ^ (a - 1) < a ^ (a - 1) :=
      Nat.pow_lt_pow_left (by omega : a - 1 < a) (by omega : a - 1 ≠ 0)
    have hC : a ^ (a - 1) ≤ a ^ (p - 2) :=
      Nat.pow_le_pow_right (n := a) (by omega : 0 < a) (by omega : a - 1 ≤ p - 2)
    exact hA.trans_lt (hB.trans_le hC)
  have h2 : p ≤ a ^ (p - 2) := by
    have h3 : p ≤ 2 ^ (p - 2) := Submission.Obl.below_p.le_two_pow_sub_two (by omega)
    exact h3.trans (Nat.pow_le_pow_left ha2 (p - 2))
  have h3 : Nat.factorial (a - 1) + p < a ^ p := by
    have hsum : Nat.factorial (a - 1) + p < a ^ (p - 2) + a ^ (p - 2) :=
      Nat.add_lt_add_of_lt_of_le h1 h2
    have hsq : 2 ≤ a ^ 2 := by
      have h4 : 2 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha2 2
      norm_num at h4
      omega
    calc Nat.factorial (a - 1) + p
        < a ^ (p - 2) + a ^ (p - 2) := hsum
      _ = 2 * a ^ (p - 2) := by ring
      _ ≤ a ^ 2 * a ^ (p - 2) := Nat.mul_le_mul_right _ hsq
      _ = a ^ p := by
            rw [← pow_add]
            congr 1
            omega
  have hfinal : Nat.factorial b + p < a ^ p :=
    (Nat.add_le_add_right hbfac p).trans_lt h3
  omega
