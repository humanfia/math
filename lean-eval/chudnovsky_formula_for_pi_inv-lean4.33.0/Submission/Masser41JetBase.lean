import Submission.HypergeometricBounds

namespace Submission.Helpers

def phi41DensePartial {R : Type*} [CommRing R]
    (a b : ℕ) (x y : R) : R :=
  ∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
    (phi41Coeff i j : R) * (i.descFactorial a : ℕ) *
      (j.descFactorial b : ℕ) * x ^ (i - a) * y ^ (j - b)

def phi41J0 : ℤ := -(640320 : ℤ) ^ 3

end Submission.Helpers
