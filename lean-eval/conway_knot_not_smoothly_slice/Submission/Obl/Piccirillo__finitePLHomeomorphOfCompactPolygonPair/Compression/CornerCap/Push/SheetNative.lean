-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/SheetNative.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeOpen
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Sheets

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Filter Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.nativeSheetChart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SheetNative.lean:11-25, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
/-- Each developing-map sheet is a smooth native chart. -/
def nativeSheetChart {Y : Type*} [TopologicalSpace Y] {q : Y → E}
    (hq : IsLocalHomeomorph q) (y : Y) :
    letI := sheetStructure hq
    PartialDiffeomorph (𝓘(ℝ, E)) (𝓘(ℝ, E)) Y E ∞ := by
  letI := sheetStructure hq
  letI := sheet_isManifold hq
  let e := chartAt E y
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ Y :=
    IsManifold.chart_mem_maximalAtlas y
  exact { e.toPartialEquiv with
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
    contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.nativeSheetChart_apply, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SheetNative.lean:27-31, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
theorem nativeSheetChart_apply {Y : Type*} [TopologicalSpace Y] {q : Y → E}
    (hq : IsLocalHomeomorph q) (x y : Y) : nativeSheetChart hq x y = q y :=
  by
    letI := sheetStructure hq
    exact sheet_chart_apply hq _ (chart_mem_atlas E x) y

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.mem_nativeSheetChart_source, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SheetNative.lean:33-37, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
theorem mem_nativeSheetChart_source {Y : Type*} [TopologicalSpace Y] {q : Y → E}
    (hq : IsLocalHomeomorph q) (x : Y) : x ∈ (nativeSheetChart hq x).source :=
  by
    letI := sheetStructure hq
    exact mem_chart_source E x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.mvfderiv_ne_zero_of_native_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SheetNative.lean:39-64, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
/-- Nonvanishing can be checked by ordinary differentiation in any smooth
native chart. -/
theorem mvfderiv_ne_zero_of_native_chart
    {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace M] [ChartedSpace F M] {f : M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ f)
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, G)) M G ∞)
    {x : M} (hx : x ∈ e.source)
    (hreg : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0) :
    mvfderiv (𝓘(ℝ, F)) f x ≠ 0 := by
  intro hz
  apply hreg
  have he := (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds (e.map_source' hx))).mdifferentiableAt (by simp)
  have hzero : mvfderiv (𝓘(ℝ, G)) (f ∘ e.symm) (e x) = 0 := by
    rw [mvfderiv_comp (e x) (hf.mdifferentiableAt (by simp)) he]
    have hleft : e.symm (e x) = x := e.left_inv' hx
    have hz' : mvfderiv (𝓘(ℝ, F)) f (e.symm (e x)) = 0 := by
      rw [hleft]
      exact hz
    rw [hz', ContinuousLinearMap.zero_comp]
  rw [mvfderiv_eq_fderiv] at hzero
  ext v
  have hv := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e x)).symm v)) hzero
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.zero_apply] using hv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.regular_scalar_on_open_sheets, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SheetNative.lean:66-99, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
/-- Restricting to an open neighborhood preserves the sheet regularity
condition on a scalar function. -/
theorem regular_scalar_on_open_sheets
    {Y : Type*} [TopologicalSpace Y] {q : Y → E} {f : Y → ℝ}
    (hq : IsLocalHomeomorph q)
    (hf : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ContDiffOn ℝ ∞ (f ∘ e.symm) e.target)
    (hreg : ∀ e : OpenPartialHomeomorph Y E, (∀ y, e y = q y) →
      ∀ x ∈ e.target, f (e.symm x) = 0 → fderiv ℝ (f ∘ e.symm) x ≠ 0)
    (U : TopologicalSpace.Opens Y) (hU : Nonempty U) :
    letI := sheetStructure hq
    ∀ x : U, f x.val = 0 → mvfderiv (𝓘(ℝ, E)) (fun y : U => f y.val) x ≠ 0 := by
  letI := sheetStructure hq
  letI := sheet_isManifold hq
  have hfs : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (fun y : U => f y.val) :=
    (contMDiff_of_smooth_sheets hq hf).comp contMDiff_subtype_val
  intro x hx
  let e := nativeSheetChart hq x.val
  let c := restrictNativeChart e U hU
  have he : x.val ∈ e.source := mem_nativeSheetChart_source hq x.val
  have hc : x ∈ c.source := by
    simpa only [c, restrictNativeChart_source, mem_preimage] using he
  have heq : ∀ y, e.toOpenPartialHomeomorph y = q y := nativeSheetChart_apply hq x.val
  have hr := hreg e.toOpenPartialHomeomorph heq (e x.val) (e.map_source' he)
    (by
      have hl : e.toOpenPartialHomeomorph.symm (e x.val) = x.val := e.left_inv' he
      rw [hl]; exact hx)
  apply mvfderiv_ne_zero_of_native_chart hfs c hc
  have hsame : ((fun y : U => f y.val) ∘ c.symm) =ᶠ[𝓝 (c x)] (f ∘ e.symm) := by
    filter_upwards [c.open_target.mem_nhds (c.map_source' hc)] with y hy
    change f (c.symm y).val = f (e.symm y)
    exact congrArg f (e.toOpenPartialHomeomorph.subtypeRestr_symm_apply hU hy)
  rw [hsame.fderiv_eq]
  exact hr

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.regular_height_on_open_sheets, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SheetNative.lean:101-129, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold | open scoped ContDiff
/-- A regular Euclidean height remains regular on an open developing-map
sheet, also after multiplication by a nonzero constant. -/
theorem regular_height_on_open_sheets
    {Y : Type*} [TopologicalSpace Y] {q : Y → E} {ρ : E → ℝ}
    (hq : IsLocalHomeomorph q) (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (c : ℝ) (hc : c ≠ 0) (U : TopologicalSpace.Opens Y) (hU : Nonempty U) :
    letI := sheetStructure hq
    ∀ x : U, c * ρ (q x.val) = 0 →
      mvfderiv (𝓘(ℝ, E)) (fun y : U => c * ρ (q y.val)) x ≠ 0 := by
  letI := sheetStructure hq
  letI := sheet_isManifold hq
  have hfs : ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, ℝ)) ∞ (fun y : U => c * ρ (q y.val)) :=
    contMDiff_const.mul ((hρ.contMDiff.comp (contMDiff_developingMap hq)).comp contMDiff_subtype_val)
  intro x hx
  let e := restrictNativeChart (nativeSheetChart hq x.val) U hU
  have he : x ∈ e.source := by
    simpa only [e, restrictNativeChart_source, mem_preimage] using mem_nativeSheetChart_source hq x.val
  have heq (y : U) : e y = q y.val := nativeSheetChart_apply hq x.val y.val
  apply mvfderiv_ne_zero_of_native_chart hfs e he
  have hsame : ((fun y : U => c * ρ (q y.val)) ∘ e.symm) =ᶠ[𝓝 (e x)] (fun z => c * ρ z) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source' he)] with z hz
    change c * ρ (q (e.symm z).val) = c * ρ z
    rw [← heq]
    have hr : e (e.symm z) = z := e.right_inv' hz
    rw [hr]
  rw [hsame.fderiv_eq, fderiv_const_mul (hρ.differentiable (by simp)).differentiableAt]
  rw [heq x]
  exact smul_ne_zero hc (hreg _ ((mul_eq_zero.mp hx).resolve_left hc))

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
