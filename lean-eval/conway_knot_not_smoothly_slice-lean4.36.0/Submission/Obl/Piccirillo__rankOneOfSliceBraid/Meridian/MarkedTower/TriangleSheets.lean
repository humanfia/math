-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TriangleSheets.lean.
-- Adapted from o150/x0392 at 715ed45, TriangleSheets.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.LiftedSelection
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.WeightSheets
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry.Section

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions Submission.Lib.LiftedPolyhedra
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry (Plane)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

theorem cuts_embedded_triangle (ι : Plane →ᵃ[ℝ] R3) (p : AffineBasis (Fin 3) ℝ Plane) :
    HasCutPlanes (ι '' TowerGeometry.triangle p) := by
  classical
  change HasCutPlanes (ι '' convexHull ℝ (range p))
  rw [ι.image_convexHull,← range_comp]
  simpa only [Finset.coe_image,Finset.coe_univ,image_univ] using
    cuts_convexHull (Finset.univ.image (ι ∘ p))

/-- The exterior of an inner triangle in a planar section is polyhedral in
physical three-space, including along its two boundary polygons. -/
theorem cuts_triangle_annulus (ι : Plane →ᵃ[ℝ] R3) (π : R3 →ᵃ[ℝ] Plane) (left : LeftInverse π ι)
    (p b : AffineBasis (Fin 3) ℝ Plane) :
    HasCutPlanes (ι '' (TowerGeometry.triangle p \ interior (TowerGeometry.triangle b))) := by
  let S (i : Fin 3) := (-(b.coord i).comp π) ⁻¹' Ici 0
  have mem (x : Plane) : ι x ∈ ⋃ i, S i ↔ x ∉ interior (TowerGeometry.triangle b) := by
    rw [mem_iUnion,TowerGeometry.triangle,b.interior_convexHull]
    change (∃ i, 0 ≤ -(b.coord i (π (ι x)))) ↔ ¬ ∀ i, 0 < b.coord i x
    simp only [left x,neg_nonneg,not_forall,not_lt]
  have image : ι '' (TowerGeometry.triangle p \ interior (TowerGeometry.triangle b)) =
      (ι '' TowerGeometry.triangle p) ∩ ⋃ i, S i := by
    ext y
    constructor
    · rintro ⟨x,⟨hp,hb⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hp,(mem x).mpr hb⟩
    · rintro ⟨⟨x,hp,rfl⟩,hz⟩
      exact ⟨x,⟨hp,(mem x).mp hz⟩,rfl⟩
  rw [image]
  exact cuts_intersection (cuts_embedded_triangle ι p)
    (HasCutPlanes.iUnion S fun i => cuts_halfspace (-(b.coord i).comp π) 0)

/-- Finite lifted sheets for the full singular triangle, its inner core, and
the embedded collar to be retained during terminal compression. -/
theorem lifted_triangle_parts {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) (ι : Plane →ᵃ[ℝ] R3) (π : R3 →ᵃ[ℝ] Plane)
    (left : LeftInverse π ι) (p b : AffineBasis (Fin 3) ℝ Plane)
    (sub : TowerGeometry.triangle b ⊆ TowerGeometry.triangle p)
    (g : C(TowerGeometry.triangle p,Y)) (F : Finset (Plane →ᵃ[ℝ] R3))
    (form : ∀ x : TowerGeometry.triangle p, ∃ L ∈ F, q (g x) = L x.val) :
    HasSheetPresentation q (range g) ∧
    HasSheetPresentation q (g '' (Subtype.val ⁻¹' TowerGeometry.triangle b)) ∧
    HasSheetPresentation q (range (g.comp (ContinuousMap.inclusion
      (show TowerGeometry.triangle p \ interior (TowerGeometry.triangle b) ⊆ TowerGeometry.triangle p
        from sdiff_subset)))) := by
  have cp := (finite_range p).isCompact_convexHull ℝ
  have cb := (finite_range b).isCompact_convexHull ℝ
  let a := g.comp (ContinuousMap.inclusion sub)
  have core : range a = g '' (Subtype.val ⁻¹' TowerGeometry.triangle b) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.val,sub x.property⟩,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.val,hx⟩,rfl⟩
  refine ⟨lifted_sheets_on_affine_plane hq ι π left cp (cuts_embedded_triangle ι p) g F form,?_,?_⟩
  · rw [← core]
    exact lifted_sheets_on_affine_plane hq ι π left cb (cuts_embedded_triangle ι b) a F
      (fun z => form ⟨z.val,sub z.property⟩)
  · exact lifted_sheets_on_affine_plane hq ι π left (cp.diff isOpen_interior)
      (cuts_triangle_annulus ι π left p b) _ F (fun z => form ⟨z.val,z.property.1⟩)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
