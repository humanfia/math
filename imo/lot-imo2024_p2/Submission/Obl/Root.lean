import ChallengeDeps
import Submission.Helpers
import Submission.Obl.order_witness
import Submission.Obl.odd_prime_obstruction
import Submission.Obl.two_adic_obstruction
import Submission.Obl.arith_dichotomy
open Imo2024P2

namespace Submission

/-- IMO 2024 Problem 2: the only pair `(a, b)` of positive integers for which
`gcd(a^n + b, b^n + a)` is eventually constant is `(1, 1)`.

The proof is assembled from the four child theorems:
* `order_witness`: an odd prime `p | ab + 1` produces exponents `m ≥ N` with
  `p | a^m + b` and `p | b^m + a`;
* `odd_prime_obstruction`: such an odd prime makes the eventual constancy impossible;
* `two_adic_obstruction`: if `a`, `b` are odd and not both `1 mod 4`, the 2-adic
  valuation of the gcd alternates with the parity of `n`, also impossible;
* `arith_dichotomy`: for `a ≠ b`, one of the two situations above always occurs.

The glue itself handles the diagonal case `a = b` (forcing `a = 1`) and the easy
direction `(1, 1)`. -/
theorem imo2024_p2 (a b : ℕ+) :
    (a, b) ∈ solutionSet ↔
    ∃ g N : ℕ+,
      ∀ n : ℕ, N ≤ n → Nat.gcd (a^n + b) (b^n + a) = g := by
  constructor
  · -- `(1, 1)` works: take `g = 2`, `N = 1`.
    intro hmem
    simp only [solutionSet, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨ha, hb⟩ := hmem
    subst ha
    subst hb
    refine ⟨2, 1, ?_⟩
    intro n hn
    simp [Nat.gcd_self]
  · rintro ⟨g, N, hg⟩
    by_cases hab : a = b
    · -- Diagonal case: `a = a` forces `a^N = a^(N+1)`, hence `a = 1`.
      subst hab
      have h1 := hg (N : ℕ) (le_refl (N : ℕ))
      have h2 := hg ((N : ℕ) + 1) (Nat.le_succ (N : ℕ))
      have h1' : (a : ℕ) ^ (N : ℕ) + (a : ℕ) = (g : ℕ) := by
        simpa [Nat.gcd_self] using h1
      have h2' : (a : ℕ) ^ ((N : ℕ) + 1) + (a : ℕ) = (g : ℕ) := by
        simpa [Nat.gcd_self] using h2
      have hpow : (a : ℕ) ^ (N : ℕ) = (a : ℕ) ^ ((N : ℕ) + 1) := by omega
      rw [pow_succ] at hpow
      have hpos : 0 < (a : ℕ) ^ (N : ℕ) := by positivity
      have ha1 : (a : ℕ) = 1 := by
        have hh : (a : ℕ) ^ (N : ℕ) * (a : ℕ) = (a : ℕ) ^ (N : ℕ) * 1 := by
          rw [mul_one]
          exact hpow.symm
        exact Nat.mul_left_cancel hpos hh
      have haPN : a = 1 := by
        apply PNat.coe_injective
        simpa using ha1
      subst haPN
      simp [solutionSet]
    · -- Non-diagonal case: the arithmetic dichotomy leaves two impossible situations.
      rcases arith_dichotomy a b hab with ⟨p, hp, hp2, hdvd⟩ | ⟨h2a, h2b, h4⟩
      · obtain ⟨m, hmN, hma, hmb⟩ := order_witness (a : ℕ) (b : ℕ) p hp hdvd (N : ℕ)
        exact False.elim (odd_prime_obstruction a b g N p m hp hp2 hdvd hmN hma hmb hg)
      · exact False.elim (two_adic_obstruction a b g N h2a h2b h4 hg)

end Submission
