import Submission.ModularPolynomial41Cusp
import Submission.Phi41

namespace Submission.Helpers

open Polynomial

noncomputable def phi41DenseDiagonal : Int[X] :=
  ∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
    monomial (i + j) (phi41Coeff i j)

def phi41DenseDiagonalCoefficient (n : Nat) : Int :=
  ∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
    if i + j = n then phi41Coeff i j else 0

lemma coeff_phi41DenseDiagonal (n : Nat) :
    phi41DenseDiagonal.coeff n = phi41DenseDiagonalCoefficient n := by
  simp [phi41DenseDiagonal, phi41DenseDiagonalCoefficient, coeff_monomial]

end Submission.Helpers
