import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.MarkedCap
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SheetDomains

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory Lib.LiftedPolyhedra

namespace BoundaryCap

variable {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {W : Set A.lift.ambient} {N : TerminalRegion A W} (H : BoundaryCap N)

abbrev domain := convexHull ℝ (range H.basis)

def side : Set (frontier N.carrier) := H.plane '' H.domain

def carrier : Set A.lift.ambient := Subtype.val '' H.side

noncomputable def chart : D ≃ₜ H.carrier := H.parameter.symm.trans
  ((H.embedding.isEmbedding.homeomorphImage H.domain).trans (IsEmbedding.subtypeVal.homeomorphImage H.side))

theorem chart_fixed (x : D) (hx : x.val ∈ frontier B) : (H.chart x).val = A.lift.disk x := by
  let z := H.parameter.symm x
  have eq : H.parameter z = x := H.parameter.apply_symm_apply x
  have hr := (H.rim z).mp (eq.symm ▸ hx)
  exact (H.fixed z hr).trans (congrArg A.lift.disk eq)

theorem within : H.carrier ⊆ W ∩ A.lift.projection ⁻¹' (A.side ∩ A.wallPatch) := by
  let := A.lift.hausdorff
  rintro _ ⟨z,_,rfl⟩
  exact N.inside (N.compact.isClosed.frontier_subset z.property)

theorem intrinsic_rim : frontier H.side = H.plane '' frontier H.domain := by
  let := A.lift.hausdorff
  have cd : IsCompact H.domain := (finite_range H.basis).isCompact_convexHull ℝ
  have closed : IsClosed H.side := (cd.image H.embedding.continuous).isClosed
  have pre : H.plane ⁻¹' H.side = H.domain := H.embedding.injective.preimage_image _
  have rim : H.plane ⁻¹' frontier H.side = frontier H.domain := by
    rw [H.embedding.isOpenMap.preimage_frontier_eq_frontier_preimage H.embedding.continuous,pre]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨w,_,rfl⟩ := closed.frontier_subset hz
    exact ⟨w,rim.subset hz,rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact rim.symm.subset hw

/-- The frontier of the chosen disk, taken intrinsically on the terminal
surface, is precisely the original lifted rim over the physical wall. -/
theorem physical_rim : Subtype.val '' frontier H.side =
    range A.lift.disk ∩ A.lift.projection ⁻¹' frontier A.side := by
  classical
  rw [H.intrinsic_rim]
  have cd : IsClosed H.domain := ((finite_range H.basis).isCompact_convexHull ℝ).isClosed
  apply Subset.antisymm
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    let w : H.domain := ⟨z,cd.frontier_subset hz⟩
    rw [H.fixed w hz]
    refine ⟨mem_range_self _,?_⟩
    change A.lift.projection (A.lift.disk (H.parameter w)) ∈ frontier A.side
    rw [A.lift.projects]
    exact (A.onWall _ (H.parameter w).property).mpr ((H.rim w).mpr hz)
  · rintro _ ⟨⟨x,rfl⟩,hx⟩
    have hr : x.val ∈ frontier B := (A.onWall _ x.property).mp ((A.lift.projects x) ▸ hx)
    let z := H.parameter.symm x
    have eq : H.parameter z = x := H.parameter.apply_symm_apply x
    have zr := (H.rim z).mp (eq.symm ▸ hr)
    exact ⟨H.plane z.val,⟨_,zr,rfl⟩,(H.fixed z zr).trans (congrArg A.lift.disk eq)⟩

/-- The marked terminal cap has a finite physical polyhedral presentation
in its original three-dimensional coordinate projection. -/
theorem sheets : ∃ (n : ℕ) (P : Fin n → PolyhedralSheet A.lift.projection), (⋃ j, (P j).image) = H.carrier := by
  let := A.lift.hausdorff
  let := N.finiteIndex
  have cut := cuts_of_polyhedral_frontier A.sideCuts
  let R (j : Fin A.sheetCount) := clipSheet (A.sheets j) (frontier A.side) isClosed_frontier cut
  have rim : (⋃ j, (R j).image) = Subtype.val '' frontier H.side := by
    simp only [R,clip_image,← iUnion_inter,A.sheetImage,H.physical_rim]
  apply sheets_of_closed_domain A.lift.localProjection N.sheets N.covers H.side _ R rim
  exact (((finite_range H.basis).isCompact_convexHull ℝ).image H.embedding.continuous).isClosed

end BoundaryCap
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
