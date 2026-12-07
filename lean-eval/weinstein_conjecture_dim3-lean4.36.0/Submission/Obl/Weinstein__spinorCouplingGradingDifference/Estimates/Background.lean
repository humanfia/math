-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/Background.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianPath
import Submission.Lib.FramedWeitzenbock
import Submission.Lib.RadialGauge

/-! # Integration and coordinate identities used by the spectral estimates -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Set Metric MeasureTheory
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Coordinate representation of a one-form in a smooth parametrization. -/
def chartForm (I : ModelWithCorners ℝ E H) (e : BoxSpace → M)
    (P : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (p : BoxSpace) : BoxSpace →L[ℝ] ℝ :=
  (P (e p)).comp (mfderiv 𝓘(ℝ,BoxSpace) I e p)

abbrev unitBall := ball (0 : BoxSpace) 1

/-- Geometric integration by parts, smooth chart pullback and volume comparison.
These facts suffice for estimates of the smooth spectrum without a completeness or
spectral-flow hypothesis. -/
class BackgroundData [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
    (g : Background a c) : Prop where
  finite : IsFiniteMeasure g.vol
  openPositive : g.vol.IsOpenPosMeasure
  divergence : ∀ (b : M → Fin 3 → ℝ), (∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) →
    Integrable (g.frame.divergence b) g.vol ∧ (∫ x, g.frame.divergence b x ∂g.vol) = 0
  comparison : ∃ J ≥ (1:ℝ), ∀ W : M → ℝ, Continuous W → (∀ x, 0 ≤ W x) →
    ((∫ x, W x ∂g.vol) ≤ J * ∑ i, ∫ p in unitBall, W (c.chart i p)) ∧
    ((∑ i, ∫ p in unitBall, W (c.chart i p)) ≤ J * ∫ x, W x ∂g.vol)
  chartSmooth : ∀ i (P : OneForm I (M := M)) p, p ∈ closedBall 0 2 →
    ContDiffAt ℝ ∞ (chartForm I (c.chart i) P) p
  chartCurvature : ∀ i {P : OneForm I (M := M)} {F : TwoForm I (M := M)}, IsExteriorDerivative I P F →
    ∀ p ∈ wideBox, ∀ v w, curv (chartForm I (c.chart i) P) p v w =
      F (c.chart i p) (mfderiv 𝓘(ℝ,BoxSpace) I (c.chart i) p v) (mfderiv 𝓘(ℝ,BoxSpace) I (c.chart i) p w)

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
