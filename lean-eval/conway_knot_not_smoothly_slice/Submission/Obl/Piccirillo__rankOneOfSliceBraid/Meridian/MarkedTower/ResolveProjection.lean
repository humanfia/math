-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/ResolveProjection.lean.
-- Adapted from o150/x0392 at 715ed45, ResolveProjection.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.GeometricGerm
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.ResolveMarkings
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.MarkedPolygons

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open CrossingDiagram (planeDomain lift_plane_point)

variable {K : SimplicialComplex ℝ R3} {c : PlanarCoordinates K}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : R3 → Y} {q : Y → R3}

/-- A transverse marked projection of a polygonal disk can be resolved in
any prescribed open neighborhood of its actual double values. This uses the
physical charts of its own mesh and retains every original rim parameter. -/
theorem PairedDiagram.resolve (N : PairedDiagram c f q) (loc : IsLocalHomeomorph q)
    (cf : ContinuousOn f K.space) (fin : K.faces.Finite)
    (outer : PolygonalCircle) (region : outer.closedRegion = planeDomain c)
    (reg : closure (interior (planeDomain c)) = planeDomain c) (cv : Convex ℝ (planeDomain c))
    {U : Set Y} (op : IsOpen U)
    (around : ∀ x ∈ planeDomain c, ∀ y ∈ planeDomain c, x ≠ y → f (c.lift x) = f (c.lift y) → f (c.lift x) ∈ U) :
    ∃ g : SlicePlane → Y, ContinuousOn g (planeDomain c) ∧ InjOn g (planeDomain c) ∧
      EqOn g (f ∘ c.lift) (frontier (planeDomain c)) ∧
      g '' planeDomain c ⊆ (f ∘ c.lift) '' planeDomain c ∪ U ∧
      ∃ F : Finset (SlicePlane →ᵃ[ℝ] R3), ∀ x ∈ planeDomain c, ∃ L ∈ F, q (g x) = L x := by
  classical
  let C := N.marking fin reg cv
  have co := cf.comp c.lift.continuous_of_finiteDimensional.continuousOn
    (fun x (hx : x ∈ planeDomain c) => (lift_plane_point c ⟨x,hx⟩).1)
  let := fin.fintype
  choose A hA using fun s : K.faces => N.faces.affine s.val s.2
  have ff : CapAttachments.PhysicalFormulas q ((planeDomain c).domRestrict (f ∘ c.lift)) := by
    refine ⟨Finset.univ.image (fun s : K.faces => (A s).comp c.lift),fun x => ?_⟩
    obtain ⟨s,hs,mem⟩ := K.mem_space_iff.mp (lift_plane_point c x).1
    exact ⟨(A ⟨s,hs⟩).comp c.lift,Finset.mem_image_of_mem _ (Finset.mem_univ (⟨s,hs⟩ : K.faces)),hA ⟨s,hs⟩ mem⟩
  have tubes (i : C.Index) : Nonempty (SheetTube q (f ∘ c.lift) (C.circle i) (C.circle (C.mate i))) :=
    CrossingDiagram.geometric_sheet_tube N.curves N.faces N.general cf loc fin reg N.clean N.two i
  have safe (i : C.Index) : (f ∘ c.lift) '' (C.circle i).carrier ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    let a : (C.circle i).carrier := ⟨x,hx⟩
    let b := C.partner i a
    exact around x (C.carrier_in i hx) b.val (C.carrier_in _ b.2)
      (fun eq => Set.disjoint_left.mp (C.disjoint (C.distinct i)) b.2 (eq ▸ hx)) (C.partner_value i a)
  obtain ⟨g,cg,ig,fix,inside,F,form⟩ := resolve_marking C outer region loc co ff tubes op safe
  exact ⟨g,cg,ig,fix,inside,F,fun x hx => form ⟨x,hx⟩⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
