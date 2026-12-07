import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.CoordinateEnergy

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating a conserved quadratic energy in a parameter. -/
theorem differentiate_energy
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} (g₀ : E →L[ℝ] E →L[ℝ] ℝ)
    {Q V : E → E} {u : E}
    (Dg : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (A B : E →L[ℝ] E)
    (hg : HasFDerivAt g Dg (Q u)) (hQ : HasFDerivAt Q A u) (hV : HasFDerivAt V B u)
    (heq : (fun z => g (Q z) (V z) (V z)) =ᶠ[𝓝 u] fun z => g₀ z z) (w : E) :
    Dg (A w) (V u) (V u) + g (Q u) (B w) (V u) + g (Q u) (V u) (B w) =
      g₀ w u + g₀ u w := by
  have hgQ : HasFDerivAt (fun z => g (Q z)) (Dg.comp A) u :=
    HasFDerivAt.comp (g := g) (f := Q) u hg hQ
  have h₁ := hgQ.clm_apply hV
  have h₂ := h₁.clm_apply hV
  have h₀ : HasFDerivAt (fun z => g₀ z z)
      ((g₀ u).comp (ContinuousLinearMap.id ℝ E) + g₀.flip u) u :=
    g₀.hasFDerivAt.clm_apply (hasFDerivAt_id u)
  have he := congrArg (fun L : E →L[ℝ] ℝ => L w)
    ((h₂.congr_of_eventuallyEq heq.symm).unique h₀)
  change g (Q u) (V u) (B w) +
    (g (Q u) (B w) + Dg (A w) (V u)) (V u) = g₀ u w + g₀ w u at he
  simp only [ContinuousLinearMap.add_apply] at he
  linarith

end CoordinateEnergy
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
