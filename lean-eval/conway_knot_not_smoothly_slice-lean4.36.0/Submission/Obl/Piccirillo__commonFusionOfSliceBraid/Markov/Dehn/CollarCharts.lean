import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HalfSpace
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.CornerRegionBoundaryModTwoVanishing.Collars
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.CornerRegionBoundaryModTwoVanishing.RegionManifold
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HilbertSmith.CornerRegionBoundaryModTwoVanishing.LocalContractibility

noncomputable section
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Metric LeanEval.KnotTheory Lib.LiftedPolyhedra
open HilbertSmith.hs_compression_surgery_open_region
open HilbertSmith.hs_corner_region_boundary_mod_two_vanishing
open HilbertSmith.hs_surface_cyclic_region_annulus

/-- The signed local product required at the boundary of a disk neighborhood. -/
theorem locally_collared_of_charts {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (flat : HasHalfSpaceCharts V) : LocallyCollared (frontier V) V := by
  intro x
  obtain ⟨e,hx,mod⟩ := normalized_halfspaces flat x.property
  exact sideChart_of_halfspace_chart e hx ((mod x.val hx).2.mp x.property)
    (fun y hy => (mod y hy).1) (fun y hy => (mod y hy).2)

/-- Étale ambient coordinates give an atlas even if different points project to the same place. -/
theorem charted_of_projection {Y : Type*} [TopologicalSpace Y] {q : Y → R3} (hq : IsLocalHomeomorph q) :
    Nonempty (ChartedSpace R3 Y) := by
  apply nonempty_chartedSpace_of_forall
  intro x
  obtain ⟨c,hx,_⟩ := hq x
  exact ⟨c,hx⟩

private def zeroPlane : {z : ℝ × DiskPlane // z.1 = 0} ≃ₜ DiskPlane where
  toFun z := z.val.2
  invFun z := ⟨(0,z),rfl⟩
  left_inv z := Subtype.ext (Prod.ext z.property.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- The intrinsic charts on the boundary use the two tangential coordinates. -/
theorem charted_frontier_of_charts {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (flat : HasHalfSpaceCharts V) : Nonempty (ChartedSpace DiskPlane (frontier V)) := by
  apply nonempty_chartedSpace_of_forall
  intro x
  obtain ⟨e,hx,mod⟩ := normalized_halfspaces flat x.property
  obtain ⟨c,hc⟩ := exists_subspace_chart_of_partialHomeomorph e (frontier V)
    {z : ℝ × DiskPlane | z.1 = 0} (fun y hy => (mod y hy).2) x hx
  exact ⟨c.transHomeomorph zeroPlane,hc⟩

/-- The same atlas gives a half-space model on the closed region. -/
theorem charted_region_of_charts {Y : Type} [TopologicalSpace Y] {q : Y → R3} (hq : IsLocalHomeomorph q)
    {V : Set Y} (flat : HasHalfSpaceCharts V) : Nonempty (ChartedSpace (EuclideanHalfSpace 3) V) := by
  apply region_chartedSpace_of_frontier_charts q hq V
  intro x hx
  obtain ⟨e,src,mod⟩ := normalized_halfspaces flat hx
  exact ⟨e,src,fun y hy => (mod y hy).1⟩

/-- The compactness hypotheses used by the covering criterion require intrinsic,
contractible neighborhood bases on both sides of the boundary sequence. -/
theorem contractible_bases_of_charts {Y : Type} [TopologicalSpace Y] {q : Y → R3} (hq : IsLocalHomeomorph q)
    {V : Set Y} (flat : HasHalfSpaceCharts V) :
    StronglyLocallyContractibleSpace V ∧ StronglyLocallyContractibleSpace (frontier V) := by
  classical
  letI := (charted_region_of_charts hq flat).some
  letI := (charted_frontier_of_charts flat).some
  letI := stronglyLocallyContractible_halfSpace_three
  letI := stronglyLocallyContractible_normed DiskPlane
  exact ⟨stronglyLocallyContractible_chartedSpace (EuclideanHalfSpace 3) V,
    stronglyLocallyContractible_chartedSpace DiskPlane (frontier V)⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
