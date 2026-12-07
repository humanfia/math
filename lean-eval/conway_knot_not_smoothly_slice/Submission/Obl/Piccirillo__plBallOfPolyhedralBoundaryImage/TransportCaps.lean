-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/TransportCaps.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.OriginalSections

/-! Transport planar cap disks through a height-preserving ambient PL homeomorphism. -/

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- The ambient map restricted to a single plane and expressed in its two
horizontal coordinate systems. -/
noncomputable def level_map (q r : Frame) (G : R3 ≃ₜ R3)
    (hs : ∀ x, height r (G x) = height q x) (t : ℝ) : SlicePlane ≃ₜ SlicePlane where
  toFun := fun z => flatten r (G (level q t z))
  invFun := fun z => flatten q (G.symm (level r t z))
  left_inv := by
    intro z
    dsimp only
    rw [level_flatten r ((hs _).trans (height_level q t z)),G.symm_apply_apply,flatten_level]
  right_inv := by
    intro z
    have hh : height q (G.symm (level r t z)) = t := by rw [← hs,G.apply_symm_apply,height_level]
    dsimp only
    rw [level_flatten q hh,G.apply_symm_apply,flatten_level]
  continuous_toFun := (flatten r).continuous_of_finiteDimensional.comp
    (G.continuous.comp (level q t).continuous_of_finiteDimensional)
  continuous_invFun := (flatten q).continuous_of_finiteDimensional.comp
    (G.symm.continuous.comp (level r t).continuous_of_finiteDimensional)

theorem level_map_formulas {q r : Frame} {G : R3 ≃ₜ R3} (hs : ∀ x, height r (G x) = height q x)
    (hg : AffineCharts G) (t : ℝ) : AffineCharts (level_map q r G hs t) :=
  ⟨(Formulas.affine (flatten r)).comp (hg.forward.comp (Formulas.affine (level q t))),
    (Formulas.affine (flatten q)).comp (hg.backward.comp (Formulas.affine (level r t)))⟩

theorem image_level_set {q r : Frame} {G : R3 ≃ₜ R3} (hs : ∀ x, height r (G x) = height q x)
    (t : ℝ) (V : Set SlicePlane) :
    G '' (level q t '' V) = level r t '' (level_map q r G hs t '' V) := by
  rw [image_image,image_image]
  apply image_congr
  intro z _
  exact (level_flatten r ((hs _).trans (height_level q t z))).symm

theorem planar_disk_image {J K : PolygonalCircle} (p : SlicePlane ≃ₜ SlicePlane)
    (h : p '' J.carrier = K.carrier) : p '' J.closedRegion = K.closedRegion := by
  apply K.eq_closedRegion_of_isCompact_frontier_eq (J.isCompact_closedRegion.image p.continuous)
  · rw [← p.image_frontier,J.frontier_closedRegion,h]
  · rw [← p.image_interior,J.interior_closedRegion]
    exact J.isConnected_interiorRegion.nonempty.image _

/-- The rim and the entire cap go to the rim and closed disk of a single member
of the target section family. This identifies caps in a simultaneous cylinder chart. -/
theorem CutHistory.transport_cap {q r : Frame} {O S : Set R3} (h : CutHistory q O S)
    {G : R3 ≃ₜ R3} (hs : ∀ x, height r (G x) = height q x) (hg : AffineCharts G)
    {a : HorizontalDisk} (ha : a ∈ h.caps) {ι : Type*} [Finite ι] {F : ι → PolygonalCircle}
    (hF : PolygonSection ((level r a.1) ⁻¹' (G '' O)) F) :
    ∃ i, G '' a.rim q = level r a.1 '' (F i).carrier ∧
      G '' a.face q = level r a.1 '' (F i).closedRegion := by
  let p := level_map q r G hs a.1
  obtain ⟨L,hL⟩ := (level_map_formulas hs hg a.1).forward
  obtain ⟨K,hK⟩ := polygon_image_of_formulas a.2 p.continuous.continuousOn p.injective.injOn L (fun x _ => hL x)
  have hsub : K.carrier ⊆ (level r a.1) ⁻¹' (G '' O) := by
    rw [hK]
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨_,h.rim_original ha (mem_image_of_mem _ hz),?_⟩
    exact (level_flatten r ((hs _).trans (height_level q a.1 z))).symm
  obtain ⟨i,hi⟩ := hF.index_of_circle K hsub
  have he : p '' a.2.carrier = (F i).carrier := hK.symm.trans hi
  exact ⟨i,(image_level_set hs a.1 _).trans (congrArg (fun Z => level r a.1 '' Z) he),
    (image_level_set hs a.1 _).trans (congrArg (fun Z => level r a.1 '' Z) (planar_disk_image p he))⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
