-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/NativeSurface.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.CornerCurve
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeLevel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerFrontier

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Metric Topology Manifold
open scoped ContDiff
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.restrictSmoothChart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeSurface.lean:16-26, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
/-- Restrict a native smooth chart to an ambient open set. -/
def restrictSmoothChart
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, G)) M G ∞)
    (U : Set M) (hU : IsOpen U) :
    PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, G)) M G ∞ :=
  { (e.toOpenPartialHomeomorph.restrOpen U hU).toPartialEquiv with
    open_source := (e.toOpenPartialHomeomorph.restrOpen U hU).open_source
    open_target := (e.toOpenPartialHomeomorph.restrOpen U hU).open_target
    contMDiffOn_toFun := e.contMDiffOn.mono inter_subset_left
    contMDiffOn_invFun := e.symm.contMDiffOn.mono inter_subset_left }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeSurface, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeSurface.lean:28-32, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
/-- The smooth surface property used below concerns its image, not a chosen
parametrization of it. -/
def NativeSurface (S : Set M) : Prop :=
  ∀ x ∈ S, ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, ℂ × ℝ)) M (ℂ × ℝ) ∞,
    x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.nativeSurface_regular_level, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeSurface.lean:34-41, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
theorem nativeSurface_regular_level [FiniteDimensional ℝ F]
    [IsManifold (𝓘(ℝ, F)) ∞ M] (hdim : Module.finrank ℝ F = 3)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ f)
    (hreg : ∀ x, f x = 0 → mvfderiv (𝓘(ℝ, F)) f x ≠ 0) :
    NativeSurface (F := F) {x | f x = 0} := by
  intro x hx
  obtain ⟨e, hxe, he, -⟩ := exists_native_level_chart hdim hf (hreg x hx)
  exact ⟨e, hxe, fun y hy => by change f y = 0 ↔ _; rw [he y hy]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeSurface.image, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeSurface.lean:43-54, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
theorem NativeSurface.image {S : Set M} (hS : NativeSurface (F := F) S)
    (D : Diffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, F)) M M ∞) :
    NativeSurface (F := F) (D '' S) := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨e, hye, he⟩ := hS y hy
  refine ⟨D.symm.toPartialDiffeomorph.trans e,
    ⟨mem_univ _, by change D.symm (D y) ∈ e.source; simpa only [D.symm_apply_apply] using hye⟩, ?_⟩
  intro x hx
  change x ∈ D '' S ↔ (e (D.symm x)).2 = 0
  rw [← he (D.symm x) hx.2]
  exact ⟨fun ⟨z, hz, hzx⟩ => by rw [← hzx, D.symm_apply_apply]; exact hz,
    fun h => ⟨D.symm x, h, D.apply_symm_apply x⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.surfacePlaneChart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeSurface.lean:56-111, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
/-- Restrict an ambient flat chart to the surface, retaining its complex
coordinate exactly. The value off the chart target is irrelevant. -/
def surfacePlaneChart {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ℂ × ℝ)) (S : Set X)
    (hS : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) (x₀ : S) :
    OpenPartialHomeomorph S ℂ := by
  classical
  let T : Set ℂ := {z | (z, (0 : ℝ)) ∈ e.target}
  have hinv (z : ℂ) (hz : z ∈ T) : e.symm (z, 0) ∈ S := by
    apply (hS _ (e.map_target hz)).mpr
    rw [e.right_inv hz]
  let f : ℂ → S := fun z => if hz : z ∈ T then ⟨e.symm (z, 0), hinv z hz⟩ else x₀
  have hzero (y : S) (hy : y.val ∈ e.source) : ((e y.val).1, (0 : ℝ)) = e y.val :=
    Prod.ext rfl ((hS y.val hy).mp y.property).symm
  refine {
    toFun := fun y => (e y.val).1
    invFun := f
    source := (Subtype.val : S → X) ⁻¹' e.source
    target := T
    map_source' := fun y hy => by
      change ((e y.val).1, (0 : ℝ)) ∈ e.target
      rw [hzero y hy]
      exact e.map_source hy
    map_target' := fun z hz => by
      change (f z).val ∈ e.source
      simp only [f, dif_pos hz]
      exact e.map_target hz
    left_inv' := ?_
    right_inv' := ?_
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
    continuousOn_toFun :=
      (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).fst
    continuousOn_invFun := ?_ }
  · intro y hy
    have hz : (e y.val).1 ∈ T := by
      change ((e y.val).1, (0 : ℝ)) ∈ e.target
      rw [hzero y hy]
      exact e.map_source hy
    apply Subtype.ext
    change (f (e y.val).1).val = y.val
    simp only [f, dif_pos hz]
    rw [hzero y hy, e.left_inv hy]
  · intro z hz
    change (e (f z).val).1 = z
    simp only [f, dif_pos hz]
    rw [e.right_inv hz]
  · rw [continuousOn_iff_continuous_restrict]
    have hc : Continuous (fun z : T => e.symm (z.val, 0)) :=
      e.continuousOn_symm.comp_continuous
        (continuous_subtype_val.prodMk continuous_const) (fun z => z.property)
    have hcf : Continuous (fun z : T => (⟨e.symm (z.val, 0), hinv z.val z.property⟩ : S)) :=
      hc.subtype_mk _
    convert hcf using 1
    funext z
    exact dif_pos z.property

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.NativeSurface.chartedSpace, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeSurface.lean:113-120, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
theorem NativeSurface.chartedSpace {S : Set M} (hS : NativeSurface (F := F) S) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) := by
  apply Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerModel.nonempty_chartedSpace_of_charts
  intro x
  obtain ⟨e, hxe, he⟩ := hS x.val x.property
  let c := surfacePlaneChart e.toOpenPartialHomeomorph S he x
  exact ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
    ⟨hxe, mem_univ _⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.native_corner_chartedSpace, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeSurface.lean:122-137, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
/-- Pair coordinates make their common zero set a one-manifold. -/
theorem native_corner_chartedSpace {a b : M → ℝ}
    (hcharts : ∀ x, a x = 0 → b x = 0 →
      ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞,
        x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y)) :
    Nonempty (ChartedSpace ℝ {x : M | a x = 0 ∧ b x = 0}) := by
  apply Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerModel.nonempty_chartedSpace_of_charts
  intro x
  obtain ⟨e, hxe, he⟩ := hcharts x.val x.property.1 x.property.2
  have hmem (y : M) (hy : y ∈ e.source) :
      y ∈ {x : M | a x = 0 ∧ b x = 0} ↔ e y ∈ cornerAxis := by
    change (a y = 0 ∧ b y = 0) ↔ (e y).1 = (0, 0)
    rw [he y hy, Prod.mk.injEq]
  obtain ⟨c, hc⟩ := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerModel.exists_subspace_chart_of_partialHomeomorph
    e.toOpenPartialHomeomorph {x : M | a x = 0 ∧ b x = 0} cornerAxis hmem x hxe
  exact ⟨c.trans cornerAxisHomeomorph.toOpenPartialHomeomorph, hc, mem_univ _⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
