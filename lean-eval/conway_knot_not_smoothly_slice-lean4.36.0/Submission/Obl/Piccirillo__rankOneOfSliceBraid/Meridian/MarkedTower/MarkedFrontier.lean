-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/MarkedFrontier.lean.
-- Adapted from o150/x0392 at 715ed45, MarkedFrontier.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.AdaptedNeighborhood
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CapPolygon
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.WeightLines
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CollarPullback

open Set Function Topology LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights
open Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Thicken a marked surface with an embedded polygonal outer collar. In the
annulus parameters the new frontier is precisely one polygon. The cap and all
points inside the neighborhood occupy its bounded side. -/
theorem polygonal_cut_of_clean_collar {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {S U : Set Y}
    (ss : HasSheetPresentation q S) (op : IsOpen U) (sub : S ⊆ U)
    {A D : Set Plane} [ContractibleSpace D] (aC : IsCompact A) (dC : IsCompact D)
    (dIn : D ⊆ interior (D ∪ A)) (a : C(A,Y)) (ai : Injective a)
    (asheets : HasSheetPresentation q (range a))
    (seam : ∀ x : A, a x ∈ S ↔ x.val ∈ D)
    (sc : IsPathConnected (Subtype.val ⁻¹' D : Set A))
    (forms : Finset (Plane →ᵃ[ℝ] R3)) (aff : ∀ z : A, ∃ L ∈ forms, q (a z) = L z.val) :
    ∃ (N : CollaredNeighborhood S U) (J : PolygonalCircle),
      HasHalfSpaceCharts N.carrier ∧ HasSheetPresentation q N.carrier ∧
      HasSheetPresentation q (frontier N.carrier) ∧
      D ∪ Subtype.val '' (a ⁻¹' N.carrier) = J.closedRegion ∧
      Subtype.val '' (a ⁻¹' frontier N.carrier) = J.carrier ∧ D ⊆ J.interiorRegion ∧
      J.closedRegion ⊆ interior (D ∪ A) := by
  classical
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp aC
  let bad : Set A := Subtype.val ⁻¹' (interior (D ∪ A))ᶜ
  have bc : IsCompact bad := (isOpen_interior.isClosed_compl.preimage continuous_subtype_val).isCompact
  let V := U \ (a '' bad)
  have vo : IsOpen V := op.sdiff (bc.image a.continuous).isClosed
  have sv : S ⊆ V := by
    intro y hy
    refine ⟨sub hy,?_⟩
    rintro ⟨x,hb,rfl⟩
    exact hb (dIn ((seam x).mp hy))
  obtain ⟨n,P,hP⟩ := ss
  obtain ⟨m,Q,hQ⟩ := asheets
  let T := ⋃ j ∈ (univ : Set (Fin m)), (Q j).image
  have target : T = range a := by simpa [T] using hQ
  let ae := Equiv.ofInjective a ai
  let onto : A ≃ₜ range a := (show Continuous ae from a.continuous.subtype_mk _).homeoOfEquivCompactToT2
  let e := onto.trans (Homeomorph.setCongr target.symm)
  have eval (x : A) : (e x).val = a x := rfl
  obtain ⟨N,w,flat,sol,bd,restr⟩ := adapted_sheet_neighborhood_weight hq P Q vo (hP ▸ sv)
  obtain ⟨R,rho,rf⟩ := restr univ
  have trace : e ⁻¹' (Subtype.val ⁻¹' (⋃ i, (P i).image) : Set T) =
      (Subtype.val ⁻¹' D : Set A) := by
    ext x
    change (e x).val ∈ (⋃ i, (P i).image) ↔ _
    rw [eval,hP]
    exact seam x
  have pull := pullback_collared_neighborhood e R
  rw [trace] at pull
  obtain ⟨B,hB⟩ := pull
  have car : B.carrier = a ⁻¹' N.carrier := by rw [hB,rho]; rfl
  have fro : frontier B.carrier = a ⁻¹' frontier N.carrier := by
    rw [hB,← e.preimage_frontier,rf]
    rfl
  have inside : D ∪ Subtype.val '' B.carrier ⊆ interior (D ∪ A) := by
    rintro x (hd | ⟨z,hz,rfl⟩)
    · exact dIn hd
    · by_contra ho
      exact (N.within (car.subset hz)).2 ⟨z,ho,rfl⟩
  obtain ⟨f,level,F,law⟩ := w
  let G := F.biUnion fun L => forms.image fun K => L.comp K
  have cf := f.continuous.comp a.continuous
  have selection (z : A) : ∃ L ∈ G, f (a z) = L z.val := by
    obtain ⟨L,hL,hz⟩ := law (a z)
    obtain ⟨K,hK,hk⟩ := aff z
    exact ⟨L.comp K,Finset.mem_biUnion.mpr ⟨L,hL,Finset.mem_image_of_mem _ hK⟩,hz.trans (congrArg L hk)⟩
  obtain ⟨lines,nc,cut⟩ := frontier_lines_of_selection ((↑) : A → Plane) continuous_subtype_val
    (fun z => f (a z)) cf G selection (1/2)
  have side : B.carrier = {z | 1/2 ≤ f (a z)} := by rw [car,level]; rfl
  obtain ⟨J,hc,hf,di⟩ := polygon_of_capped_neighborhood aC.isClosed dC B sc inside lines nc (side ▸ cut)
  let N' : CollaredNeighborhood (⋃ i, (P i).image) U := { N with
    within := N.within.trans sdiff_subset
    collarWithin := N.collarWithin.trans sdiff_subset }
  rw [← hP]
  exact ⟨N',J,flat,sol,bd,car ▸ hc,fro ▸ hf,di,hc.ge.trans inside⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
