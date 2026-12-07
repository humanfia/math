import Submission.Obl.SphereFlow__surface_poisson_normalization.Curvature
import Submission.Obl.SphereFlow__surface_poisson_normalization.Hessian
import Submission.Obl.SphereFlow__surface_poisson_normalization.Mean

set_option linter.unusedSectionVars false

open Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  [MeasurableSpace M]

/-- The remaining analytic input: the scalar Laplacian is onto the smooth
functions of integral zero. The measure in this interface must be chosen so
that this property holds. -/
def MeanZeroPoissonSolvable (μ : Measure M) : Prop :=
  ∀ f : Scalars I M, (∫ x, f x ∂μ) = 0 →
    ∃ v : Scalars I M, ∀ (X Y : Fields I M) (x : M),
      metricForm x X X = 1 → metricForm x Y Y = 1 → metricForm x X Y = 0 →
      hessian cov v X X x + hessian cov v Y Y x = f x

/-- Once a mean-zero Poisson solver is available, the average curvature gives
exactly the positive normalization constant required by the surface flow. -/
lemma normalize_positive_source
    (μ : Measure M) [IsFiniteMeasure μ] [NeZero μ]
    (hsolve : MeanZeroPoissonSolvable cov μ)
    (K : Scalars I M) (hK : Integrable K μ) (hpos : ∀ x, 0 < K x) :
    ∃ (v : Scalars I M) (k : ℝ), 0 < k ∧
      ∀ (X Y : Fields I M) (x : M),
        metricForm x X X = 1 → metricForm x Y Y = 1 → metricForm x X Y = 0 →
        hessian cov v X X x + hessian cov v Y Y x = K x - k := by
  let k := (∫ x, K x ∂μ) / μ.real Set.univ
  obtain ⟨hk, _, hmean⟩ := positive_average_and_centered_integral μ K hK hpos
  let f : Scalars I M := ⟨fun x ↦ K x - k, K.contMDiff.sub contMDiff_const⟩
  obtain ⟨v, hv⟩ := hsolve f hmean
  exact ⟨v, k, hk, hv⟩

end Submission.Obl.SphereFlow__surface_poisson_normalization
