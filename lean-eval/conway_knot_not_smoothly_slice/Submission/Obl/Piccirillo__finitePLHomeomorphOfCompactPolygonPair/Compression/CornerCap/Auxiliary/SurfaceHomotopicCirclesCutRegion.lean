-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfaceHomotopicCirclesCutRegion.lean.
import Mathlib

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceHomotopicCirclesCutRegion
section

open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_homotopic_circles_cut_region.isOpen_real_image, obligation o160, Submission/Obl/hs_surface_homotopic_circles_cut_region/ChartedEmbedding.lean:9-24, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_homotopic_circles_cut_region | open Set Topology
theorem isOpen_real_image (f : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hf : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, b, hxab, hnh, habU⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds hx)
  have hx' : x ∈ Ioo a b := by
    simpa only [interior_Icc] using mem_interior_iff_mem_nhds.mpr hnh
  have hab : a ≤ b := hxab.1.trans hxab.2
  have hc := hf.mono habU
  have hm := hc.strictMonoOn_of_injOn_Icc' hab (hi.mono habU)
  refine ⟨f '' Ioo a b, image_mono (Ioo_subset_Icc_self.trans habU), ?_, ⟨x, hx', rfl⟩⟩
  rcases hm with hm | hm
  · rw [hc.image_Ioo_of_strictMonoOn hab hm]
    exact isOpen_Ioo
  · rw [hc.image_Ioo_of_strictAntiOn hab hm]
    exact isOpen_Ioo

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceHomotopicCirclesCutRegion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceHomotopicCirclesCutRegion
section

open Set Topology
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (ℝ) M] [ChartedSpace (ℝ) N]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_homotopic_circles_cut_region.isOpen_range_real_charted, obligation o160, Submission/Obl/hs_surface_homotopic_circles_cut_region/ChartedEmbedding.lean:30-43, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_homotopic_circles_cut_region | open Set Topology | variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (ℝ) M] [ChartedSpace (ℝ) N]
theorem isOpen_range_real_charted (f : M → ℝ)
    (hf : Continuous f) (hi : Function.Injective f) : IsOpen (range f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x, rfl⟩
  let e := chartAt (ℝ) x
  have hopen : IsOpen ((f ∘ e.symm) '' e.target) :=
    isOpen_real_image _ _ e.open_target
      (hf.comp_continuousOn e.continuousOn_symm)
      (fun y hy z hz h => e.symm.injOn hy hz (hi h))
  refine ⟨(f ∘ e.symm) '' e.target, ?_, hopen, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact mem_range_self _
  · exact ⟨e x, e.map_source (mem_chart_source _ x),
      congrArg f (e.left_inv (mem_chart_source _ x))⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_homotopic_circles_cut_region.isOpenMap_of_real_charted_injective, obligation o160, Submission/Obl/hs_surface_homotopic_circles_cut_region/ChartedEmbedding.lean:45-70, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_homotopic_circles_cut_region | open Set Topology | variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (ℝ) M] [ChartedSpace (ℝ) N]
theorem isOpenMap_of_real_charted_injective (f : M → N) (hf : Continuous f)
    (hi : Function.Injective f) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  let c := chartAt (ℝ) (f x)
  let V := U ∩ f ⁻¹' c.source
  have hV : IsOpen V := hU.inter (c.open_source.preimage hf)
  have hxV : x ∈ V := ⟨hx, mem_chart_source _ _⟩
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  let := hV.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := ChartedSpace.comp (ℝ) M V
  let g : V → ℝ := fun y => c (f y.val)
  have hgc : Continuous g :=
    c.continuousOn.comp_continuous (hf.comp continuous_subtype_val) (fun y => y.property.2)
  have hgi : Function.Injective g := by
    intro y z hyz
    exact Subtype.ext (hi (c.injOn y.property.2 z.property.2 hyz))
  have hgo : IsOpen (range g) := isOpen_range_real_charted g hgc hgi
  have hgt : range g ⊆ c.target := by
    rintro _ ⟨y, rfl⟩
    exact c.map_source y.property.2
  refine ⟨c.symm '' range g, ?_, c.isOpen_image_symm_of_subset_target hgo hgt, ?_⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y.val, y.property.1, (c.left_inv y.property.2).symm⟩
  · exact ⟨g ⟨x, hxV⟩, mem_range_self _, c.left_inv hxV.2⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceHomotopicCirclesCutRegion

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceHomotopicCirclesCutRegion
section

open Set Topology Complex

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_homotopic_circles_cut_region.realChartedCircle, obligation o160, Submission/Obl/hs_surface_homotopic_circles_cut_region/DetectorTopology.lean:13-17, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_homotopic_circles_cut_region | open Set Topology Complex | section
@[instance_reducible] def realChartedCircle : ChartedSpace ℝ Circle := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.piUnique fun _ => ℝ)
  let : ChartedSpace ℝ (EuclideanSpace ℝ (Fin 1)) := e.symm.chartedSpace
  exact ChartedSpace.comp ℝ (EuclideanSpace ℝ (Fin 1)) Circle

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceHomotopicCirclesCutRegion
