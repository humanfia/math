-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/NativeMaximum.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SmoothMaximum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Filter Topology Manifold
open scoped ContDiff
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M] {a b : M → ℝ} {δ : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.contMDiff_roundedMax, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeMaximum.lean:24-29, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M] {a b : M → ℝ} {δ : ℝ}
/-- Smoothness of the rounded maximum on a manifold. -/
theorem contMDiff_roundedMax (hδ : 0 < δ)
    (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b) :
    ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ (fun x => roundedMax δ (a x) (b x)) := by
  have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => roundedMax δ p.1 p.2) :=
    (contDiff_roundedMax hδ).contMDiff
  have hp : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => (a x, b x)) :=
    ha.prodMk_space hb
  change ContMDiff _ _ _ ((fun p : ℝ × ℝ => roundedMax δ p.1 p.2) ∘ (fun x => (a x, b x)))
  exact hm.comp hp

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
