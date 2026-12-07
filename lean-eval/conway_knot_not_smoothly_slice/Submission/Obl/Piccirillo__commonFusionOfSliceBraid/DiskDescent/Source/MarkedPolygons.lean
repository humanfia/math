-- Adapted from this LOT tree, o150/x0355 at 2b735e0,
-- Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/MarkedPolygons.lean.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.PairedPosition
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.PolygonMarkings

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source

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

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source
