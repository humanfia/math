import ChallengeDeps
import Submission.Operator
import Submission.Bridge

open LeanEval.Analysis

namespace Submission

theorem gleason_theorem_separable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hdim : 3 ≤ Module.rank ℂ H)
    (f : SphereFrameFunction H) :
    ∃ ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      ∀ x : Metric.sphere (0 : H) 1,
        f.f x = (inner ℂ (x : H) (ρ (x : H))).re := by
  have horth : ∀ x y : H, inner ℂ x y = 0 →
      Helpers.frameQuadratic f (x + y) + Helpers.frameQuadratic f (x - y) =
        2 * (Helpers.frameQuadratic f x + Helpers.frameQuadratic f y) := by
    intro x y hxy
    exact (Helpers.frameDefect_eq_zero_iff f x y).mp
      (Helpers.frameDefect_eq_zero_of_orthogonal f hdim hxy)
  have hpar :=
    Helpers.frameQuadratic_parallelogram_of_orthogonal f hdim horth
  exact Helpers.exists_positive_frameOperator f hpar

end Submission
