-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/SurfaceDomain.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

/-- Invariance of domain for a map between two surfaces, expressed on any
open subset of the source. The chosen plane models may differ by charts. -/
theorem open_range_surface [PlaneFacts] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    {U : Set X} (ou : IsOpen U) (f : U → Y) (cf : Continuous f) (inj : Injective f) : IsOpen (range f) := by
  let E := EuclideanSpace ℝ (Fin 2)
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u,rfl⟩
  let ch := chartAt E u.val
  let O := ch '' (U ∩ ch.source)
  have op : IsOpen O := ch.isOpen_image_of_subset_source (ou.inter ch.open_source) inter_subset_right
  have uc : u.val ∈ ch.source := mem_chart_source _ _
  have xo : ch u.val ∈ O := mem_image_of_mem _ ⟨u.property,uc⟩
  have back (z : O) : ch.symm z.val ∈ U ∩ ch.source := by
    obtain ⟨x,hx,h⟩ := z.property
    rw [← h,ch.left_inv hx.2]
    exact hx
  have tgt (z : O) : z.val ∈ ch.target := by
    obtain ⟨x,hx,h⟩ := z.property
    exact h ▸ ch.map_source hx.2
  let g (z : O) : U := ⟨ch.symm z.val,(back z).1⟩
  have cg : Continuous g := (ch.continuousOn_symm.comp_continuous continuous_subtype_val tgt).subtype_mk _
  have ig : Injective g := fun z w h => Subtype.ext (ch.symm.injOn (tgt z) (tgt w) (congrArg Subtype.val h))
  have openPatch := PlaneFacts.openDisk op (f ∘ g) (cf.comp cg) (inj.comp ig)
  refine Filter.mem_of_superset (openPatch.mem_nhds ?_) (range_comp_subset_range ..)
  exact ⟨⟨ch u.val,xo⟩,congrArg f (Subtype.ext (ch.left_inv uc))⟩

noncomputable abbrev pair_plane_chart : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2)) (F := ℝ × ℝ)
    (by simp [Module.finrank_prod])).toHomeomorph.chartedSpace

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
