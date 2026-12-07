import Mathlib.RingTheory.Filtration
namespace Submission.Lib.PrimeEisensteinQuotient
universe u v
variable {T : Type u} [CommRing T]
def eisensteinValue (p r : ℕ) : ℕ := if r = p then 1 else 1 + r
def eisensteinIdeal (p : ℕ) (op : ℕ → T) : Ideal T :=
  Ideal.span {z | ∃ r : ℕ, r.Prime ∧ z = op r - eisensteinValue p r}
end Submission.Lib.PrimeEisensteinQuotient
