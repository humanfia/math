-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/NativeLevel.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.HeightChart

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_native_level_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeLevel.lean:17-47, lib 73afa41051ce.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold Mathoverflow1973 | open scoped ContDiff
/-- A regular scalar function on a smooth three-manifold is the last coordinate
of a smooth chart with complex tangential coordinate. This normalizes the native
height chart from pinned `LeanPool.HopfProblem`, `Recognition/Smale1.lean`. -/
theorem exists_native_level_chart
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M]
    (hdim : Module.finrank ℝ F = 3)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ f)
    {x : M} (hx : mvfderiv (𝓘(ℝ, F)) f x ≠ 0) :
    ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, ℂ × ℝ)) M (ℂ × ℝ) ∞,
      x ∈ e.source ∧ (∀ y ∈ e.source, (e y).2 = f y) ∧ e x = (0, f x) := by
  have hreg : x ∉ Smale.ManifoldMorse.criticalPoints F f := by
    intro hcrit
    apply hx
    change mfderiv (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) f x = 0 at hcrit
    simp only [mvfderiv, hcrit, ContinuousLinearMap.comp_zero]
  obtain ⟨e, hxe, he, hecenter⟩ := Smale.RegularLevel.exists_native_height_chart hf hreg
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1))) =
      Module.finrank ℝ ℂ := by simp [hdim]
  let j : EuclideanSpace ℝ (Fin (Module.finrank ℝ F - 1)) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq hn
  let L := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr j).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℂ)
  refine ⟨e.trans L.toDiffeomorph.toPartialDiffeomorph, ⟨hxe, mem_univ _⟩, ?_, ?_⟩
  · intro y hy
    change (L (e y)).2 = f y
    exact he y hy.1
  · change L (e x) = (0, f x)
    rw [hecenter]
    change (j 0, f x) = _
    rw [map_zero]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
