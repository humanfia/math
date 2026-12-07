-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/CornerDiffeomorph.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Sheets
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCoordinates

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_native_corner_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/CornerDiffeomorph.lean:13-55, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Manifold | open scoped ContDiff
/-- Upgrade the exact smooth corner coordinates to a partial diffeomorphism
for the atlas pulled back by q. -/
theorem exists_native_corner_chart
    {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ} {ψ : Y → ℝ}
    (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hψ : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target)
    {y : Y}
    (hρreg : fderiv ℝ ρ (q y) ≠ 0)
    (htrans : ∀ e : OpenPartialHomeomorph Y E, (∀ z, e z = q z) →
      y ∈ e.source → ∀ c : ℝ,
        fderiv ℝ (ψ ∘ e.symm) (q y) ≠ c • fderiv ℝ ρ (q y)) :
    letI := sheetStructure hq
    ∃ Φ : PartialDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, (ℝ × ℝ) × ℝ))
        Y ((ℝ × ℝ) × ℝ) ∞,
      y ∈ Φ.source ∧ ∀ z ∈ Φ.source, (Φ z).1 = (ρ (q z), ψ z) := by
  letI := sheetStructure hq
  letI := sheet_isManifold hq
  let e := chartAt E y
  have heq := sheet_chart_apply hq e (chart_mem_atlas E y)
  have hy : y ∈ e.source := mem_chart_source E y
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ Y := IsManifold.chart_mem_maximalAtlas y
  obtain ⟨φ, hyφ, -, hφ, hφs, hfirst, -⟩ :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCoordinates.exists_three_dimensional_corner_chart e.open_target (e.map_source hy)
      hρ.contDiffOn (hψ e heq) (by simpa only [heq] using hρreg)
      (by simpa only [heq] using htrans e heq hy)
  let c : PartialDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E)) Y E ∞ :=
    { e.toPartialEquiv with
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  let d : PartialDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, (ℝ × ℝ) × ℝ))
      E ((ℝ × ℝ) × ℝ) ∞ :=
    { φ.toPartialEquiv with
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := hφ.contMDiffOn
      contMDiffOn_invFun := hφs.contMDiffOn }
  refine ⟨c.trans d, ⟨hy, hyφ⟩, ?_⟩
  intro z hz
  change (φ (e z)).1 = _
  rw [hfirst, Function.comp_apply, e.left_inv hz.1, heq]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
