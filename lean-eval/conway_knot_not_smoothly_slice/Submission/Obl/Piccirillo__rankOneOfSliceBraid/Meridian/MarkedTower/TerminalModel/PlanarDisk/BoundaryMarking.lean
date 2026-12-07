-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/BoundaryMarking.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/BoundaryMarking.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/BoundaryMarking.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/BoundaryMarking.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskMarkings
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.EmbeddedDisk

noncomputable section

open Set Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel

private def planeMap {A B : Set Plane} (e : A ≃ₜ B) (x : Plane) : Plane := by
  classical exact if hx : x ∈ A then (e ⟨x,hx⟩).val else 0

private theorem planeMap_apply {A B : Set Plane} (e : A ≃ₜ B) (x : A) :
    planeMap e x.val = (e x).val := by simp [planeMap,x.2]

private theorem planeMap_cont {A B : Set Plane} (e : A ≃ₜ B) : ContinuousOn (planeMap e) A := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_subtype_val.comp e.continuous).congr (fun x => (planeMap_apply e x).symm)

private theorem planeMap_inj {A B : Set Plane} (e : A ≃ₜ B) : InjOn (planeMap e) A := by
  intro x hx y hy h
  rw [planeMap_apply e ⟨x,hx⟩,planeMap_apply e ⟨y,hy⟩] at h
  exact congrArg Subtype.val (e.injective (Subtype.ext h))

private theorem planeMap_frontier {A B : Set Plane} (ac : IsClosed A) (bc : IsClosed B)
    (e : A ≃ₜ B) : planeMap e '' frontier A = frontier B := by
  rw [ac.frontier_eq,bc.frontier_eq]
  ext z
  constructor
  · rintro ⟨x,⟨ha,hi⟩,rfl⟩
    rw [planeMap_apply e ⟨x,ha⟩]
    exact ⟨(e ⟨x,ha⟩).2,fun h => hi ((interior_on_surfaces e ⟨x,ha⟩).mpr h)⟩
  · rintro ⟨hb,hi⟩
    let x := e.symm ⟨z,hb⟩
    have ex : e x = ⟨z,hb⟩ := e.apply_symm_apply _
    refine ⟨x.val,⟨x.2,fun h => hi ?_⟩,(planeMap_apply e x).trans (congrArg Subtype.val ex)⟩
    simpa only [ex] using (interior_on_surfaces e x).mp h

/-- A homeomorphism of a closed polygonal region onto a compact planar set
whose boundary map has finitely many affine formulas has a PL replacement
with exactly the same boundary values. -/
theorem mark_planar_chart (J : PolygonalCircle) {T : Set Plane} (ct : IsCompact T)
    (e : J.closedRegion ≃ₜ T) (F : Finset (Plane →ᵃ[ℝ] Plane))
    (form : ∀ x : J.closedRegion, x.val ∈ J.carrier → ∃ L ∈ F, (e x).val = L x.val) :
    ∃ d : J.closedRegion ≃ₜ T, (∀ x : J.closedRegion, x.val ∈ J.carrier → (d x).val = (e x).val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  classical
  let g := planeMap e
  have sub : J.carrier ⊆ J.closedRegion := J.frontier_closedRegion ▸ J.isCompact_closedRegion.isClosed.frontier_subset
  have cont := (planeMap_cont e).mono sub
  have inj := (planeMap_inj e).mono sub
  have fg (x : Plane) (hx : x ∈ J.carrier) : ∃ L ∈ F, g x = L x := by
    rw [show g x = (e ⟨x,sub hx⟩).val from planeMap_apply e ⟨x,sub hx⟩]
    exact form ⟨x,sub hx⟩ hx
  obtain ⟨K,hK⟩ := polygon_image_of_formulas J cont inj F fg
  have rim : g '' J.carrier = frontier T := J.frontier_closedRegion ▸
    planeMap_frontier J.isCompact_closedRegion.isClosed ct.isClosed e
  have interiorPoint : (interior T).Nonempty := by
    obtain ⟨x,hx⟩ := J.isConnected_interiorRegion.nonempty
    have hi : x ∈ interior J.closedRegion := J.interior_closedRegion.symm ▸ hx
    exact ⟨_,(interior_on_surfaces e ⟨x,interior_subset hi⟩).mp hi⟩
  have reg := K.eq_closedRegion_of_isCompact_frontier_eq ct (rim.symm.trans hK.symm) interiorPoint
  obtain ⟨s,hs,⟨B,hB,hr,hreg⟩,_⟩ := K.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  let q := (s.image T).trans (Homeomorph.setCongr (reg.symm ▸ hreg))
  have qf : ChartFormulas q := .of_ambient hs.forward (fun _ => rfl)
  have qi : ChartFormulas q.symm := .of_ambient hs.backward (fun _ => rfl)
  obtain ⟨G,hG⟩ := hs.forward
  have forms (x : Plane) (hx : x ∈ J.carrier) :
      ∃ L ∈ Finset.image₂ AffineMap.comp G F, (s ∘ g) x = L x := by
    obtain ⟨A,ha,ea⟩ := fg x hx
    obtain ⟨B,hb,eb⟩ := hG (g x)
    exact ⟨B.comp A,Finset.mem_image₂.mpr ⟨B,hb,A,ha,rfl⟩,eb.trans (congrArg B ea)⟩
  obtain ⟨m,hm,mf,mi⟩ := mark_plane_polygon J hB (s ∘ g)
    (s.continuous.comp_continuousOn cont) (fun _ hx _ hy h => inj hx hy (s.injective h))
    (by rw [image_comp,← hK,hr]) _ forms
  refine ⟨m.trans q.symm,fun x hx => ?_,mf.trans qi,qf.trans mi⟩
  have h : m x = q (e x) := Subtype.ext ((hm x hx).trans (congrArg s (planeMap_apply e x)))
  change (q.symm (m x)).val = (e x).val
  rw [h,q.symm_apply_apply]

/-- Keep a spatial disk parametrization fixed on its polygonal rim. A PL
planar chart of the image suffices even when the given interior
parametrization has only topological regularity. -/
theorem mark_spatial_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : PolygonalCircle) {D : Set E} {T : Set Plane} (ct : IsCompact T)
    (e : J.closedRegion ≃ₜ D) (m : T ≃ₜ D) (mf : ChartFormulas m) (mi : ChartFormulas m.symm)
    (F : Finset (Plane →ᵃ[ℝ] E))
    (form : ∀ x : J.closedRegion, x.val ∈ J.carrier → ∃ A ∈ F, (e x).val = A x.val) :
    ∃ d : J.closedRegion ≃ₜ D, (∀ x : J.closedRegion, x.val ∈ J.carrier → (d x).val = (e x).val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  classical
  let q := e.trans m.symm
  obtain ⟨G,hG⟩ := mi
  have forms (x : J.closedRegion) (hx : x.val ∈ J.carrier) :
      ∃ L ∈ Finset.image₂ AffineMap.comp G F, (q x).val = L x.val := by
    obtain ⟨A,ha,ea⟩ := form x hx
    obtain ⟨B,hb,eb⟩ := hG (e x)
    exact ⟨B.comp A,Finset.mem_image₂.mpr ⟨B,hb,A,ha,rfl⟩,eb.trans (congrArg B ea)⟩
  obtain ⟨k,hk,kf,ki⟩ := mark_planar_chart J ct q _ forms
  refine ⟨k.trans m,fun x hx => ?_,kf.trans mf,(show ChartFormulas m.symm from ⟨G,hG⟩).trans ki⟩
  have eq : k x = m.symm (e x) := Subtype.ext (hk x hx)
  change (m (k x)).val = (e x).val
  rw [eq,m.apply_symm_apply]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
