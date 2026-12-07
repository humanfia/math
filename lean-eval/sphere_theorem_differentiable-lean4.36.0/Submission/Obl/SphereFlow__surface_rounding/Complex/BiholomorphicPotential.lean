import Submission.Obl.SphereFlow__surface_rounding.Complex.RoundPotentialGlue
import Submission.Obl.SphereFlow__surface_rounding.Complex.HolomorphicCharts

namespace Submission.Obl.SphereFlow__surface_rounding.Complex
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M]

/-- The analytic and regularity fields for a round potential come from a biholomorphism. -/
def roundPotentialDataOfBiholomorph
    (c : M → PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞)
    (hc : ∀ x, x ∈ (c x).source) (hcatlas : ∀ x, (c x).toOpenPartialHomeomorph ∈ atlas ℂ M)
    (l : M → M → ℝ) (hl : ∀ x, ContMDiff I 𝓘(ℝ, ℝ) ∞ (l x))
    (htrans : ∀ x y p, p ∈ (c x).source → p ∈ (c y).source →
      DifferentiableAt ℂ ((c y) ∘ (c x).symm) (c x p) ∧
      deriv ((c y) ∘ (c x).symm) (c x p) ≠ 0 ∧
      Real.log ‖deriv ((c y) ∘ (c x).symm) (c x p)‖ = l y p - l x p)
    (F : M ≃ₜ OnePoint ℂ) (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hFi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm) : RoundPotentialData (I := I) F where
  chart := c
  mem_source := hc
  conf := l
  conf_smooth := hl
  transition := htrans
  analytic := fun x _ he _ hy hey => analyticAt_in_charts hF (hcatlas x) he hy hey
  regular := fun x _ he _ hy hey => deriv_in_charts_ne_zero F hF hFi (hcatlas x) he hy hey

end Submission.Obl.SphereFlow__surface_rounding.Complex
