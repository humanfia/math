import Mathlib
import ChallengeDeps
import Submission.Obl.qfree_meets_cofactor
set_option linter.unusedVariables false

/-!
# `Submission.least_admissible`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.least_admissible`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/least_admissible/`
belong to this obligation.
-/

theorem Submission.least_admissible : ∀ a : ℕ → ℕ, IsValidSeq a → (∀ n : ℕ, a (n + 1) ≤ a n + a 0) → (∀ d : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → 1 < d → ∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d) → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → a 0 < b → ∃ m : ℕ, b = a m) → ∀ d e q : ℕ, (∀ n : ℕ, 1 < Nat.gcd d (a n)) → (∀ f : ℕ, f ∣ d → f ≠ d → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → (∀ n : ℕ, 1 < Nat.gcd e (a n)) → (∀ f : ℕ, f ∣ e → f ≠ e → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → d ≠ e → Nat.Prime q → a 0 < q → q ∣ d → q ∣ e → (∀ p : ℕ, Nat.Prime p → p ∣ d → p ∣ e → p = q) → (∀ u : ℕ, (∀ n : ℕ, 1 < Nat.gcd u (a n)) → ¬ q ∣ u → 1 < Nat.gcd u (d / q) ∧ 1 < Nat.gcd u (e / q)) → (∀ X : ℕ, a 0 ≤ X → ∃ n : ℕ, X < a n ∧ a n ≤ X + 2 * (a 0) ∧ ¬ q ∣ a n) → (∃ p : ℕ, Nat.Prime p ∧ p ≤ a 0 ∧ p ∣ d / q) → ∀ T c : ℕ, 1 < T → (∀ n : ℕ, 1 < Nat.gcd T (a n)) → q ∣ T → (∀ b : ℕ, (∀ n : ℕ, 1 < Nat.gcd b (a n)) → 1 < b → b < T → ¬ q ∣ b) → (∀ n : ℕ, 1 < Nat.gcd c (a n)) → (∀ f : ℕ, f ∣ c → f ≠ c → ¬ (∀ n : ℕ, 1 < Nat.gcd f (a n))) → ¬ q ∣ c → T = q * c → ∀ u : ℕ, (∀ n : ℕ, 1 < Nat.gcd u (a n)) → 1 < u → c ≤ u := by
  intro a hvalid hgap hsmall hH d e q hd hadd he hadd_e hde hq hqD hqd hqe huniq hA1 hA2 hA3
    T c hT1 hTadm hqT hTmin hcA hcAtom hqnc hTqc u huA hu1
  -- `q * u` is admissible (a multiple of the admissible `u`), and `q` divides it.
  have hqu_adm : ∀ n : ℕ, 1 < Nat.gcd (q * u) (a n) :=
    Submission.Obl.qfree_meets_cofactor.adm_mul_left hvalid huA q
  have hqu_gt_one : 1 < q * u := by
    have hq2 : 2 ≤ q := hq.two_le
    have hu2 : 2 ≤ u := by omega
    have h : 2 * 2 ≤ q * u := Nat.mul_le_mul hq2 hu2
    omega
  -- Minimality of `T` among the positive `q`-divisible admissible numbers.
  have hTle : T ≤ q * u := by
    by_contra h
    have hlt : q * u < T := by omega
    exact hTmin (q * u) hqu_adm hqu_gt_one hlt (dvd_mul_right q u)
  rw [hTqc] at hTle
  exact Nat.le_of_mul_le_mul_left hTle hq.pos
