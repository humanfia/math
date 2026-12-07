-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/ScalarChainRule.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.scalar_derivative_along_integralCurve, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/ScalarChainRule.lean:11-26, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Manifold | open scoped ContDiff
/- Adapted from the private declaration
   `Smale.FlowConstruction.hasDerivAt_comp_integralCurve` in pinned
   `LeanPool.HopfProblem`, `Recognition/Smale2.lean`. -/
theorem scalar_derivative_along_integralCurve
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ f)
    {v : (x : M) → TangentSpace (𝓘(ℝ, F)) x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) (t : ℝ) :
    HasDerivAt (f ∘ γ) (mvfderiv (𝓘(ℝ, F)) f (γ t) (v (γ t))) t := by
  have hc := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hγ t)
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasMFDerivAt_iff_hasFDerivAt.mp
  apply hc.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change (mvfderiv (𝓘(ℝ, F)) f (γ t)) ((NormedSpace.fromTangentSpace t r) • v (γ t)) =
    (NormedSpace.fromTangentSpace t r) • (mvfderiv (𝓘(ℝ, F)) f (γ t)) (v (γ t))
  exact map_smul _ _ _

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
