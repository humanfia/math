-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/DoublePolygons.lean.
-- Adapted from o150/x0392 at 715ed45, DoublePolygons.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoubleEdgeIncidence
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SegmentGraph

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}

def nodes (M : CrossingDiagram K f) : Set (R3 × R3) := range M.a ∪ range M.b

def firstNode (M : CrossingDiagram K f) (e : CrossingPair K f) : M.nodes :=
  ⟨M.a e,Or.inl ⟨e,rfl⟩⟩

def lastNode (M : CrossingDiagram K f) (e : CrossingPair K f) : M.nodes :=
  ⟨M.b e,Or.inr ⟨e,rfl⟩⟩

theorem distinct_nodes (M : CrossingDiagram K f) (e : CrossingPair K f) : M.firstNode e ≠ M.lastNode e :=
  fun eq => M.ne₁ e (congrArg (fun n : M.nodes => n.val.1) eq)

def graph (M : CrossingDiagram K f) := endpointGraph M.firstNode M.lastNode M.distinct_nodes

/-- Polygonal circles with their exact graph-component labels in the source plane. -/
structure CurveRealization (M : CrossingDiagram K f) (c : PlanarCoordinates K) where
  circle : M.graph.ConnectedComponent → PolygonalCircle
  disjoint : Pairwise (fun i j => Disjoint (circle i).carrier (circle j).carrier)
  carrier : ∀ i w, w ∈ (circle i).carrier ↔ ∃ e : CrossingPair K f, M.firstNode e ∈ i.supp ∧
    ∃ z ∈ segment ℝ (M.a e) (M.b e), c.project z.1 = w

/-- For an immersed planar disk with at most two sheets and a clean boundary, its entire
source double locus is a finite disjoint union of actual polygonal circles. -/
theorem realize_curves (M : CrossingDiagram K f) (c : PlanarCoordinates K) (fin : K.faces.Finite)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space))
    (two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z) :
    Finite M.graph.ConnectedComponent ∧ Nonempty (M.CurveRealization c) := by
  classical
  let := CrossingPair.finite K f fin
  let : Finite M.nodes := ((finite_range M.a).union (finite_range M.b)).to_subtype
  let P : (R3 × R3) →ᵃ[ℝ] SlicePlane := c.project.comp AffineMap.fst
  let G (z : R3 × R3) := z.1 ∈ K.space ∧ z.2 ∈ K.space ∧ z.1 ≠ z.2 ∧ f z.1 = f z.2
  have valid {z : R3 × R3} {i : CrossingPair K f} (h : z ∈ segment ℝ (M.a i) (M.b i)) : G z := by
    have hz : z ∈ orderedFacePoints f i.s i.t := M.points i ▸ h
    exact ⟨K.convexHull_subset_space i.hs hz.1,K.convexHull_subset_space i.ht hz.2.1,hz.2.2⟩
  have atNode (z : M.nodes) : ∃ e : CrossingPair K f, z.val = M.a e ∨ z.val = M.b e := by
    rcases z.2 with ⟨e,h⟩ | ⟨e,h⟩
    · exact ⟨e,Or.inl h.symm⟩
    · exact ⟨e,Or.inr h.symm⟩
  have bound {z : R3 × R3} {e : CrossingPair K f} (h : z = M.a e ∨ z = M.b e) : G z :=
    valid (i := e) (h.elim (fun eq => eq ▸ left_mem_segment ℝ (M.a e) (M.b e))
      (fun eq => eq ▸ right_mem_segment ℝ (M.a e) (M.b e)))
  have nodeValid (z : M.nodes) : G z.val := by obtain ⟨e,h⟩ := atNode z; exact bound h
  have inj {x y : R3 × R3} (hx : G x) (hy : G y) (eq : P x = P y) : x = y := by
    have h₁ := c.left.injOn hx.1 hy.1 eq
    have eq₂ : f x.1 = f y.2 := (congrArg f h₁).trans hy.2.2.2
    apply Prod.ext h₁
    exact ((two _ hx.1 _ hx.2.1 _ hy.2.1 hx.2.2.2 eq₂).resolve_left hx.2.2.1).resolve_left
      (fun same => hy.2.2.1 (h₁.symm.trans same))
  let p (v : M.nodes) := P v.val
  have pi : Injective p := fun x y eq => Subtype.ext (inj (nodeValid x) (nodeValid y) eq)
  have separate : Injective (fun i => ({M.firstNode i,M.lastNode i} : Set M.nodes)) := by
    intro i j eq
    apply M.injective_ends
    rcases Set.pair_eq_pair_iff.mp eq with h | h
    · exact Set.pair_eq_pair_iff.mpr (Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
    · exact Set.pair_eq_pair_iff.mpr (Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
  have around (v : M.nodes) : ∃ i j, i ≠ j ∧ ∀ k, (v = M.firstNode k ∨ v = M.lastNode k) ↔ k = i ∨ k = j := by
    obtain ⟨e,he⟩ := atNode v
    have h := nodeValid v
    obtain ⟨l,r,lr,inc⟩ := M.two_cells_at_endpoint c fin reg e he (clean _ h.1 _ h.2.1 h.2.2.1 h.2.2.2)
      (clean _ h.2.1 _ h.1 h.2.2.1.symm h.2.2.2.symm)
    exact ⟨l,r,lr,fun k => (Subtype.ext_iff.or Subtype.ext_iff).trans (inc k)⟩
  have draw (i : CrossingPair K f) : P '' segment ℝ (M.a i) (M.b i) =
      segment ℝ (p (M.firstNode i)) (p (M.lastNode i)) := image_segment ℝ P _ _
  have meet (i j : CrossingPair K f) (ne : i ≠ j) (x : SlicePlane)
      (hi : x ∈ segment ℝ (p (M.firstNode i)) (p (M.lastNode i)))
      (hj : x ∈ segment ℝ (p (M.firstNode j)) (p (M.lastNode j))) :
      ∃ v : M.nodes, (v = M.firstNode i ∨ v = M.lastNode i) ∧
        (v = M.firstNode j ∨ v = M.lastNode j) ∧ x = p v := by
    rw [← draw] at hi hj
    obtain ⟨u,hu,rfl⟩ := hi
    obtain ⟨v,hv,eq⟩ := hj
    obtain rfl := inj (valid hv) (valid hu) eq
    obtain ⟨atI,atJ⟩ := M.meets_at_ends ne hu hv
    have node : v ∈ M.nodes := atI.elim (fun h => Or.inl ⟨i,h.symm⟩) (fun h => Or.inr ⟨i,h.symm⟩)
    exact ⟨⟨v,node⟩,atI.imp Subtype.ext Subtype.ext,atJ.imp Subtype.ext Subtype.ext,rfl⟩
  obtain ⟨C,dis,marked⟩ := marked_polygons_of_segments M.firstNode M.lastNode M.distinct_nodes p pi separate around meet
  refine ⟨inferInstance,⟨C,dis,fun i w => (marked i w).trans ?_⟩⟩
  constructor
  · rintro ⟨e,he,hx⟩
    exact ⟨e,he,show w ∈ P '' segment ℝ (M.a e) (M.b e) from (draw e).symm ▸ hx⟩
  · rintro ⟨e,he,z,hz,rfl⟩
    exact ⟨e,he,draw e ▸ mem_image_of_mem P hz⟩

theorem CurveRealization.covers (M : CrossingDiagram K f) (c : PlanarCoordinates K) (C : M.CurveRealization c)
    (pure : ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s) :
    c.project '' {x ∈ K.space | ∃ y ∈ K.space, x ≠ y ∧ f x = f y} = ⋃ i, (C.circle i).carrier := by
  ext w
  constructor
  · rintro ⟨x,⟨hx,y,hy,ne,eq⟩,rfl⟩
    obtain ⟨e,he⟩ := (M.covers pure (x,y)).mp ⟨hx,hy,ne,eq⟩
    let i := M.graph.connectedComponentMk (M.firstNode e)
    exact mem_iUnion.mpr ⟨i,(C.carrier i _).mpr ⟨e,rfl,(x,y),he,rfl⟩⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨e,_,z,hz,rfl⟩ := (C.carrier i _).mp hi
    have mem : z ∈ orderedFacePoints f e.s e.t := M.points e ▸ hz
    exact ⟨z.1,⟨K.convexHull_subset_space e.hs mem.1,z.2,K.convexHull_subset_space e.ht mem.2.1,mem.2.2⟩,rfl⟩

/-- For an immersed planar disk with at most two sheets and a clean boundary, its entire
source double locus is a finite disjoint union of actual polygonal circles. -/
theorem polygonal_locus (M : CrossingDiagram K f) (c : PlanarCoordinates K) (fin : K.faces.Finite)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space))
    (two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z) :
    Finite M.graph.ConnectedComponent ∧ ∃ C : M.graph.ConnectedComponent → PolygonalCircle,
      Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) ∧
      c.project '' {x ∈ K.space | ∃ y ∈ K.space, x ≠ y ∧ f x = f y} = ⋃ i, (C i).carrier := by
  obtain ⟨finite,⟨C⟩⟩ := M.realize_curves c fin reg clean two
  exact ⟨finite,C.circle,C.disjoint,C.covers M c (c.triangles_cover fin reg)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram
