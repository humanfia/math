-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlanarDisk/SpatialDisk.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlanarDisk/SpatialDisk.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlanarDisk/SpatialDisk.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlanarDisk/SpatialDisk.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskTriangles
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.ModelFacts
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.ModelTriangles
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.PlanarDisk.BoundaryMarking
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon

noncomputable section

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane IsTriangle)
open scoped Topology

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel

/-- Triangles affine in the ambient source coordinates provide a finite
selection of formulas for the corresponding subtype homeomorphism. -/
theorem formulas_of_pieces {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Set E} {B : Set F} (e : A ≃ₜ B) {f : E → F} {n : ℕ}
    (h : PiecewiseAffineOn n A f) (he : ∀ x : A, f x.val = (e x).val) : ChartFormulas e := by
  classical
  obtain ⟨S,_,cover,piece⟩ := h
  choose L hL using fun t : S => piece t.val t.2
  refine ⟨Finset.univ.image L,fun x => ?_⟩
  have inside : x.val ∈ ⋃ s ∈ S, convexHull ℝ (range s) := cover.symm ▸ x.2
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp inside
  exact ⟨L ⟨s,hs⟩,Finset.mem_image_of_mem L (Finset.mem_univ _),(he x).symm.trans (hL ⟨s,hs⟩ hx)⟩

/-- Flatten a finite embedded spatial complex whose entire space is a
topological disk. The planar model and its inverse are affine on finite
families of nondegenerate triangles. -/
theorem model_of_spatial_complex (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    {C : Set Plane} (cc : IsCompact C) (reg : closure (interior C) = C)
    (e : C ≃ₜ K.space) : Nonempty (PlanarModel K.space) := by
  let f := diskTrace e
  have cont : ContinuousOn f C := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp e.continuous).congr fun x => (diskTrace_apply e x).symm)
  have inj : InjOn f C := by
    intro x hx y hy eq
    have ev := (diskTrace_apply e ⟨x,hx⟩).symm.trans (eq.trans (diskTrace_apply e ⟨y,hy⟩))
    exact congrArg Subtype.val (e.injective (Subtype.ext ev))
  have onto : f '' C = K.space := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      change diskTrace e x ∈ K.space
      rw [show diskTrace e x = (e ⟨x,hx⟩).val from diskTrace_apply e ⟨x,hx⟩]
      exact (e ⟨x,hx⟩).2
    · intro y hy
      let x := e.symm ⟨y,hy⟩
      exact ⟨x.val,x.2,(diskTrace_apply e x).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩))⟩
  obtain ⟨T,ind,meet,space⟩ := DiskTriangles.triangle_family K fin cc reg f cont inj onto
  let R := familyRealization T ind meet
  have rs : R.support = K.space := (familyRealization_support T ind meet).trans space.symm
  let q := (R.homeomorph.trans (Homeomorph.setCongr rs)).trans e.symm
  have model := exists_planar_model R (continuous_subtype_val.comp q.continuous)
    (Subtype.val_injective.comp q.injective)
  exact rs ▸ model

/-- A finite physical triangulation of a disk realizes the prescribed
polygonal boundary parametrization exactly, with affine formulas for the
disk map and inverse. -/
theorem marked_complex_chart (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    (J : PolygonalCircle) {C : Set Plane} (jc : J.closedRegion = C) (e : C ≃ₜ K.space)
    (F : Finset (Plane →ᵃ[ℝ] R3))
    (form : ∀ x : C, x.val ∈ frontier C → ∃ A ∈ F, (e x).val = A x.val) :
    ∃ d : C ≃ₜ K.space, (∀ x : C, x.val ∈ frontier C → (d x).val = (e x).val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  subst C
  have reg : closure (interior J.closedRegion) = J.closedRegion := by rw [J.interior_closedRegion]; rfl
  obtain ⟨M⟩ := model_of_spatial_complex K fin J.isCompact_closedRegion reg e
  have mf := formulas_of_pieces M.equiv M.piecewise M.param_eq
  have mi := formulas_of_pieces M.equiv.symm M.inverse_piecewise (fun x => M.inverse_eq x.2)
  rw [J.frontier_closedRegion] at form ⊢
  exact mark_spatial_chart J M.complex.isCompact_support e M.equiv mf mi F form

/-- A topological chart from a closed triangle to a finite spatial disk
which is PL on the three sides extends there to a PL chart in both
directions with the same spatial image. -/
theorem triangle_chart (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite)
    {C : Set Plane} (hc : IsTriangle C) (e : C ≃ₜ K.space) (F : Finset (Plane →ᵃ[ℝ] R3))
    (form : ∀ x : C, x.val ∈ frontier C → ∃ A ∈ F, (e x).val = A x.val) :
    ∃ d : C ≃ₜ K.space, (∀ x : C, x.val ∈ frontier C → (d x).val = (e x).val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  obtain ⟨s,hs,rfl⟩ := hc
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨s,hs,hs.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  exact marked_complex_chart K fin (trianglePolygon b) (trianglePolygon_region b) e F form

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
