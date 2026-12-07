import Submission.Lib.MonopoleCurve

/-! # Stationary action values with residual and spectral-window errors -/

noncomputable section

namespace Submission.Lib.FloerStationaryApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Negative endpoint modes that can enter the nonnegative spectral window. -/
def negativeRank (r : ℝ) (u : Configuration I M) (δ : ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {v | ∃ ev ∈ Set.Ico (-δ) 0, Eigen g r u 1 ev v})

/-- The permitted change from the physical straight-path index counts small
modes separately on the two sides of zero, with zero on the positive side. -/
def approximateValues (h : OneForm I (M := M)) (r : ℝ) (d : ℤ) (K δ : ℝ) : Set ℝ :=
  {v | ∃ (u : Configuration I M) (j : ℤ),
    ContMDiff I 𝓘(ℝ, Spinor) ∞ u.spinor ∧ IsExteriorDerivative I u.potential u.curvature ∧
    (∀ x, realPair (u.spinor x) (u.spinor x) ≤ K) ∧
    (∀ x, ‖g.frame.dirac (g.frame.components u.potential) u.spinor x‖ ≤ δ) ∧
    (∀ x i, |g.frame.magnetic u.curvature x i -
      r * (moment i (u.spinor x) - g.frame.components a x i) -
      g.frame.curl (g.frame.components h) x i| ≤ δ) ∧
    HasGrading g r u j ∧ j - (windowRank g r u 1 δ : ℤ) ≤ d ∧
    d ≤ j + (negativeRank g r u δ : ℤ) ∧ v = Submission.Lib.MonopoleCurve.criticalValue g h r u}

end Submission.Lib.FloerStationaryApproximation
