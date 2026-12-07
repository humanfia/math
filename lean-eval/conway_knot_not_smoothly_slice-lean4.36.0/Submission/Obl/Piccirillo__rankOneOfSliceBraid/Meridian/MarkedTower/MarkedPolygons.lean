-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/MarkedPolygons.lean.
-- Adapted from o150/x0392 at 715ed45, MarkedPolygons.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PairedPosition

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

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

open CrossingDiagram
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {g : R3 → Y} {q : Y → R3}

noncomputable def PairedDiagram.marking {c : PlanarCoordinates K} (N : PairedDiagram c g q)
    (fin : K.faces.Finite) (reg : closure (interior (planeDomain c)) = planeDomain c)
    (cv : Convex ℝ (planeDomain c)) : MarkedPolygons (planeDomain c) (g ∘ c.lift) := by
  let M := N.diagram
  let C := N.curves
  let promise := M.paired_markings c C fin N.two
  let F := promise.choose
  have hF := promise.choose_spec
  choose b fiber fw bw using hF
  have deep := C.deep_caps cv N.clean
  have inside (i) (u : (C.circle i).carrier) : u.val ∈ planeDomain c := interior_subset (deep i
    ((C.circle i).isCompact_closedRegion.isClosed.frontier_subset ((C.circle i).frontier_closedRegion.symm ▸ u.2)))
  refine ⟨M.graph.ConnectedComponent,N.finite,C.circle,C.disjoint,deep,M.componentExchange,
    M.exchange_involutive,N.free,b,fun i => ⟨F,fw i⟩,fun i => ⟨F,bw i⟩,?_⟩
  intro x hx y hy
  constructor
  · intro eq
    by_cases same : x = y
    · exact Or.inl same
    obtain ⟨i,hi⟩ := C.mem_circle_of_double (c.triangles_cover fin reg) hx hy same eq
    let a : (C.circle i).carrier := ⟨x,hi⟩
    have px := lift_plane_point c ⟨x,hx⟩
    have py := lift_plane_point c ⟨y,hy⟩
    have pb := lift_plane_point c ⟨(b i a).val,inside _ (b i a)⟩
    rcases (fiber i a).2.2.2.2 (c.lift y) py.1 eq with k | k
    · exact (same (px.2.symm.trans ((congrArg c.project k.symm).trans py.2))).elim
    · exact Or.inr ⟨i,a,rfl,py.2.symm.trans ((congrArg c.project k).trans pb.2)⟩
  · rintro (rfl | ⟨i,a,rfl,rfl⟩)
    · rfl
    · exact (fiber i a).2.2.2.1

theorem PairedDiagram.marked_polygons {c : PlanarCoordinates K} (N : PairedDiagram c g q)
    (fin : K.faces.Finite) (reg : closure (interior (planeDomain c)) = planeDomain c)
    (cv : Convex ℝ (planeDomain c)) : Nonempty (MarkedPolygons (planeDomain c) (g ∘ c.lift)) :=
  ⟨N.marking fin reg cv⟩

namespace MarkedPolygons

variable {D : Set SlicePlane} {f : SlicePlane → Y} (C : MarkedPolygons D f)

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
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
