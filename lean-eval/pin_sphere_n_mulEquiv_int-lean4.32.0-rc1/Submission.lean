import Mathlib
import Submission.DiagonalBase
import Submission.Helpers
import Submission.SphereBijective
import Submission.SphereClassificationReduction
import Submission.SphereDegree
import Submission.SphereGenerator
import Submission.SphereRegularApprox

namespace Submission

theorem pin_sphere_n_mulEquiv_int (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    Nonempty
      (HomotopyGroup.Pi (n + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) x ≃*
        Multiplicative ℤ) := by
  cases n with
  | zero =>
      exact DiagonalBase.piOneRealCircleNonemptyMulEquivInt x
  | succ n =>
      apply Helpers.nonemptyMulEquivIntOfZPowersHomBijective _
        (SphereGenerator.generatorClassAt (n + 1) x)
      exact SphereBijective.generatorZPowersHomAt_bijective x

end Submission
