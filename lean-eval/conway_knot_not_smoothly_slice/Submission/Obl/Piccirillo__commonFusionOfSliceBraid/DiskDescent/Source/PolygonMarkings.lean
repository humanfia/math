-- Adapted from this LOT tree, o150/x0355 at 2b735e0,
-- Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/MarkedPolygons.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CyclePolygons
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalPolyhedron

open Set Function
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source

/-- The data on double curves that persists after changing the triangulation or
excising part of the source disk. The coincidence assertion is in the tower space. -/
structure MarkedPolygons (D : Set SlicePlane) {Y : Type*} (f : SlicePlane → Y) where
  Index : Type
  finite : Finite Index
  circle : Index → PolygonalCircle
  disjoint : Pairwise (fun i j => Disjoint (circle i).carrier (circle j).carrier)
  deep : ∀ i, (circle i).closedRegion ⊆ interior D
  mate : Index → Index
  involutive : Involutive mate
  distinct : ∀ i, mate i ≠ i
  partner : ∀ i, (circle i).carrier ≃ₜ (circle (mate i)).carrier
  affine : ∀ i, ∃ A : Finset (SlicePlane →ᵃ[ℝ] SlicePlane), ∀ x, ∃ L ∈ A, (partner i x).val = L x.val
  inverseAffine : ∀ i, ∃ A : Finset (SlicePlane →ᵃ[ℝ] SlicePlane), ∀ y, ∃ L ∈ A, ((partner i).symm y).val = L y.val
  coincidences : ∀ x ∈ D, ∀ y ∈ D, f x = f y ↔ x = y ∨
    ∃ (i : Index) (a : (circle i).carrier), x = a.val ∧ y = (partner i a).val


namespace MarkedPolygons

variable {Y : Type*} {D : Set SlicePlane} {f : SlicePlane → Y} (C : MarkedPolygons D f)

theorem carrier_in (i) : (C.circle i).carrier ⊆ D :=
  (fun _ hx => interior_subset (C.deep i ((C.circle i).isCompact_closedRegion.isClosed.frontier_subset
    ((C.circle i).frontier_closedRegion.symm ▸ hx))))

theorem partner_value (i : C.Index) (x : (C.circle i).carrier) : f x.val = f (C.partner i x).val :=
  (C.coincidences _ (C.carrier_in i x.2) _ (C.carrier_in _ (C.partner i x).2)).mpr (Or.inr ⟨i,x,rfl,rfl⟩)

theorem exact_partner (i : C.Index) (a : (C.circle i).carrier) {y : SlicePlane} (hy : y ∈ D)
    (eq : f a.val = f y) : y = a.val ∨ y = (C.partner i a).val := by
  rcases (C.coincidences _ (C.carrier_in i a.2) _ hy).mp eq with h | ⟨j,z,h,rfl⟩
  · exact Or.inl h.symm
  obtain rfl : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (C.disjoint ne) a.2 (h ▸ z.2)
  exact Or.inr (congrArg (fun u => (C.partner i u).val) (Subtype.ext h.symm))

theorem injective_of_empty [IsEmpty C.Index] : InjOn f D := by
  intro x hx y hy eq
  exact ((C.coincidences _ hx _ hy).mp eq).resolve_right (fun ⟨i,_⟩ => isEmptyElim i)

theorem has_curve (fail : ¬ InjOn f D) : Nonempty C.Index := by
  by_contra! no
  exact fail C.injective_of_empty

end MarkedPolygons
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source
