-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/Sheets.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfacePi2Vanishing
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Manifold
open scoped ContDiff
variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.sheetStructure, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/Sheets.lean:15-17, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Manifold | open scoped ContDiff | variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
/-- The accepted pullback atlas, specialized to the developing map q. -/
abbrev sheetStructure (hq : IsLocalHomeomorph q) : ChartedSpace E Y :=
  Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfacePi2Vanishing.chartedSpace_of_localHomeomorph hq

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.sheet_chart_apply, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/Sheets.lean:19-26, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Manifold | open scoped ContDiff | variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
/-- Every chart in this atlas has q as its forward function. -/
theorem sheet_chart_apply (hq : IsLocalHomeomorph q) :
    letI := sheetStructure hq
    ∀ e ∈ atlas E Y, ∀ y, e y = q y := by
  letI := sheetStructure hq
  rintro e ⟨x, rfl⟩ y
  change (chartAt E (q x)) ((hq.localInverseAt x).symm y) = q y
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, hq.localInverseAt_symm, id_eq]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.sheet_isManifold, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/Sheets.lean:28-43, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Manifold | open scoped ContDiff | variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
/-- The transition functions of the pulled-back atlas are the identity on
their domains, so this atlas is smooth. -/
theorem sheet_isManifold (hq : IsLocalHomeomorph q) :
    letI := sheetStructure hq
    IsManifold (𝓘(ℝ, E)) ∞ Y := by
  letI := sheetStructure hq
  apply isManifold_of_contDiffOn (𝓘(ℝ, E)) ∞ Y
  intro e e' he he'
  have heq := sheet_chart_apply hq e he
  have heq' := sheet_chart_apply hq e' he'
  have h : ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
    apply contDiffOn_id.congr
    intro x hx
    change e' (e.symm x) = x
    rw [heq', ← heq, e.right_inv hx.1]
  simpa only [mfld_simps] using h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.contMDiff_of_smooth_sheets, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/Sheets.lean:45-58, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Manifold | open scoped ContDiff | variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
/-- The frozen smoothness-in-sheets condition is ordinary manifold smoothness
for the atlas pulled back from Euclidean space. -/
theorem contMDiff_of_smooth_sheets (hq : IsLocalHomeomorph q) {ψ : Y → ℝ}
    (hψ : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ContDiffOn ℝ ∞ (ψ ∘ e.symm) e.target) :
    letI := sheetStructure hq
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ ψ := by
  letI := sheetStructure hq
  letI := sheet_isManifold hq
  rw [contMDiff_iff]
  refine ⟨continuous_of_smooth_sheets hq hψ, ?_⟩
  intro x y
  have h := hψ (chartAt E x) (sheet_chart_apply hq _ (chart_mem_atlas E x))
  simpa only [mfld_simps] using h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.contMDiff_developingMap, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/Sheets.lean:60-76, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Manifold | open scoped ContDiff | variable {Y : Type*} [TopologicalSpace Y] {q : Y → E}
/-- The developing map itself is smooth in its pulled-back atlas. -/
theorem contMDiff_developingMap (hq : IsLocalHomeomorph q) :
    letI := sheetStructure hq
    ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ q := by
  letI := sheetStructure hq
  letI := sheet_isManifold hq
  rw [contMDiff_iff]
  refine ⟨hq.continuous, ?_⟩
  intro x y
  let e := chartAt E x
  have heq := sheet_chart_apply hq e (chart_mem_atlas E x)
  have h : ContDiffOn ℝ ∞ (q ∘ e.symm) e.target := by
    apply contDiffOn_id.congr
    intro z hz
    change q (e.symm z) = z
    rw [← heq, e.right_inv hz]
  simpa only [mfld_simps] using h

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
