-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/InnermostDoubleCap.lean.
-- Adapted from o150/x0392 at 715ed45, InnermostDoubleCap.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.IsolatedPolygons
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PartnerMarkings
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.InnermostPolygon
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TouchingPolygons
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Coning

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (compact_subset_convex_of_frontier)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane innermost_polygon polygon_separates)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.CurveRealization

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y} {M : CrossingDiagram K f}
variable {c : PlanarCoordinates K} (C : M.CurveRealization c)

theorem mem_circle_of_double (pure : ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s)
    {x y : SlicePlane} (hx : x ∈ planeDomain c) (hy : y ∈ planeDomain c) (ne : x ≠ y)
    (eq : f (c.lift x) = f (c.lift y)) : ∃ i, x ∈ (C.circle i).carrier := by
  let p : planePairs c f := ⟨(⟨x,hx⟩,⟨y,hy⟩),fun e => ne (congrArg Subtype.val e),eq⟩
  exact iUnion_eq_univ_iff.mp (C.occurrence_cover pure) p

theorem deep_caps (cv : Convex ℝ (planeDomain c))
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (planeDomain c))
    (i : M.graph.ConnectedComponent) : (C.circle i).closedRegion ⊆ interior (planeDomain c) := by
  apply compact_subset_convex_of_frontier (C.circle i).isCompact_closedRegion cv.interior
  rw [(C.circle i).frontier_closedRegion]
  intro x hx
  obtain ⟨e,he,z,mem,rfl⟩ := (C.carrier i x).mp hx
  obtain ⟨aa,bb,ne,eq⟩ := M.valid_ordered (i := i) (z := z) ⟨e,he,mem⟩
  exact clean _ aa _ bb ne eq

/-- An innermost double curve bounds an embedded cap whose open disk has no other
preimages anywhere on the source disk. Its mate either surrounds the whole cap
strictly or bounds a disjoint closed disk. -/
theorem choose_innermost (fin : K.faces.Finite) (pure : ∀ x ∈ K.space,
    ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s) (cv : Convex ℝ (planeDomain c))
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (planeDomain c))
    (two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z)
    (free : ∀ i, M.componentExchange i ≠ i) (collision : ¬ InjOn f K.space) :
    ∃ i : M.graph.ConnectedComponent,
      let J := C.circle i
      let P := C.circle (M.componentExchange i)
      J.closedRegion ⊆ interior (planeDomain c) ∧ P.closedRegion ⊆ interior (planeDomain c) ∧
      InjOn (f ∘ c.lift) J.closedRegion ∧
      (∀ x ∈ interior J.closedRegion, ∀ y ∈ planeDomain c, f (c.lift x) = f (c.lift y) → x = y) ∧
      (J.closedRegion ⊆ interior P.closedRegion ∨ Disjoint J.closedRegion P.closedRegion) := by
  classical
  let := CrossingPair.finite K f fin
  let : Finite M.nodes := ((finite_range M.a).union (finite_range M.b)).to_subtype
  have : Nonempty M.graph.ConnectedComponent := by
    by_contra emp
    apply collision
    intro x hx y hy eq
    by_contra ne
    obtain ⟨e,_⟩ := (M.covers pure (x,y)).mp ⟨hx,hy,ne,eq⟩
    exact emp ⟨M.graph.connectedComponentMk (M.firstNode e)⟩
  obtain ⟨i,other,clear⟩ := innermost_polygon C.circle C.disjoint
  let J := C.circle i
  let P := C.circle (M.componentExchange i)
  have deep := C.deep_caps cv clean
  have away : Disjoint J.closedRegion P.carrier := other _ (free i)
  have uniqueIn (x) (hx : x ∈ J.interiorRegion) (y) (hy : y ∈ planeDomain c) (eq : f (c.lift x) = f (c.lift y)) :
      x = y := by
    by_contra ne
    have hD := interior_subset (deep i (show x ∈ J.closedRegion from subset_closure hx))
    obtain ⟨k,hk⟩ := C.mem_circle_of_double pure hD hy ne eq
    exact Set.disjoint_left.mp clear hx (mem_iUnion.mpr ⟨k,hk⟩)
  obtain ⟨_,partner⟩ := M.paired_markings c C fin two
  obtain ⟨b,fib,_,_⟩ := partner i
  refine ⟨i,deep _,deep _,?_,fun x hx => uniqueIn x (J.interior_closedRegion ▸ hx),?_⟩
  · intro x hx y hy eq
    by_contra ne
    have xd := interior_subset (deep i hx)
    have yd := interior_subset (deep i hy)
    have rim : x ∈ J.carrier := (J.closedRegion_eq_union ▸ hx).resolve_left (fun h => ne (uniqueIn x h y yd eq))
    let a : (C.circle i).carrier := ⟨x,rim⟩
    have ly := lift_plane_point c ⟨y,yd⟩
    have lx := lift_plane_point c ⟨x,xd⟩
    have pb := (b a).property
    have pd : (b a).val ∈ planeDomain c := interior_subset (deep _ (P.isCompact_closedRegion.isClosed.frontier_subset
      (show (b a).val ∈ frontier P.closedRegion from P.frontier_closedRegion.symm ▸ pb)))
    have lp := lift_plane_point c ⟨(b a).val,pd⟩
    rcases (fib a).2.2.2.2 (c.lift y) ly.1 eq with e | e
    · exact ne (lx.2.symm.trans ((congrArg c.project e.symm).trans ly.2))
    · have same : y = (b a).val := ly.2.symm.trans ((congrArg c.project e).trans lp.2)
      exact Set.disjoint_left.mp away hy (same ▸ pb)
  · rcases polygon_separates P J.isConnected_closedRegion.isPreconnected away with h | h
    · exact Or.inl (P.interior_closedRegion.symm ▸ h)
    · exact Or.inr (P.disjoint_closedRegion_exteriorRegion.symm.mono_left h)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.CurveRealization
