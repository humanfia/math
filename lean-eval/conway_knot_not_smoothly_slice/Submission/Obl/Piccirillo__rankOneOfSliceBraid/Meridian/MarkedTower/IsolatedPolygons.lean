-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/IsolatedPolygons.lean.
-- Adapted from o150/x0392 at 715ed45, IsolatedPolygons.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.ComponentExchange
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (SlicePlane)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y} (M : CrossingDiagram K f)

abbrev planeDomain (c : PlanarCoordinates K) := c.project '' K.space

abbrev planePairs (c : PlanarCoordinates K) (f : R3 → Y) := pairs ((planeDomain c).domRestrict (f ∘ c.lift))

theorem lift_plane_point (c : PlanarCoordinates K) (x : planeDomain c) :
    c.lift x.val ∈ K.space ∧ c.project (c.lift x.val) = x.val := by
  rcases x with ⟨_,a,ha,rfl⟩
  change c.lift (c.project a) ∈ K.space ∧ c.project (c.lift (c.project a)) = c.project a
  rw [c.left ha]
  exact ⟨ha,rfl⟩

def record (c : PlanarCoordinates K) {i : M.graph.ConnectedComponent} (z : M.orderedCurve i) : planePairs c f := by
  obtain ⟨ha,hb,ne,eq⟩ := M.valid_ordered z.2
  let a : planeDomain c := ⟨c.project z.val.1,mem_image_of_mem _ ha⟩
  let b : planeDomain c := ⟨c.project z.val.2,mem_image_of_mem _ hb⟩
  refine ⟨(a,b),fun e => ne (c.left.injOn ha hb (congrArg Subtype.val e)),?_⟩
  change f (c.lift (c.project z.val.1)) = f (c.lift (c.project z.val.2))
  rwa [c.left ha,c.left hb]

theorem continuous_record (c : PlanarCoordinates K) (i : M.graph.ConnectedComponent) :
    Continuous (M.record c (i := i)) := by
  have cp := c.project.continuous_of_finiteDimensional
  exact ((cp.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _ |>.prodMk
    ((cp.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _

theorem record_surjective (c : PlanarCoordinates K) (pure : ∀ x ∈ K.space,
    ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s) (p : planePairs c f) :
    ∃ (i : M.graph.ConnectedComponent) (z : M.orderedCurve i), M.record c z = p := by
  let x := p.val.1
  let y := p.val.2
  have hx := lift_plane_point c x
  have hy := lift_plane_point c y
  have ne : c.lift x.val ≠ c.lift y.val := fun e => p.2.1 (Subtype.ext
    (hx.2.symm.trans ((congrArg c.project e).trans hy.2)))
  let z := (c.lift x.val,c.lift y.val)
  obtain ⟨e,mem⟩ := (M.covers pure z).mp ⟨hx.1,hy.1,ne,p.2.2⟩
  let i := M.graph.connectedComponentMk (M.firstNode e)
  refine ⟨i,⟨z,e,rfl,mem⟩,Subtype.ext (Prod.ext (Subtype.ext hx.2) (Subtype.ext hy.2))⟩

namespace CurveRealization
variable {M} {c : PlanarCoordinates K} (C : M.CurveRealization c)

def occurrence (i : M.graph.ConnectedComponent) : Set (planePairs c f) :=
  {p | p.val.1.val ∈ (C.circle i).carrier}

theorem record_occurs (i : M.graph.ConnectedComponent) (z : M.orderedCurve i) : M.record c z ∈ C.occurrence i := by
  obtain ⟨e,he,hz⟩ := z.2
  exact (C.carrier _ _).mpr ⟨e,he,z.val,hz,rfl⟩

theorem disjoint_occurrences : Pairwise (fun i j => Disjoint (C.occurrence i) (C.occurrence j)) :=
  fun _ _ ne => Set.disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (C.disjoint ne) hi hj)

theorem occurrence_cover (pure : ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s) :
    ⋃ i, C.occurrence i = univ := by
  apply iUnion_eq_univ_iff.mpr
  intro p
  obtain ⟨i,z,rfl⟩ := M.record_surjective c pure p
  exact ⟨i,C.record_occurs i z⟩

theorem clopen_occurrence [Finite M.graph.ConnectedComponent]
    (pure : ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s) (i : M.graph.ConnectedComponent) :
    IsClopen (C.occurrence i) := by
  have closed (j) : IsClosed (C.occurrence j) := (C.circle j).isCompact_carrier.isClosed.preimage
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have comp : (C.occurrence i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set M.graph.ConnectedComponent), C.occurrence j := by
    ext p
    constructor
    · intro hp
      obtain ⟨j,hj⟩ := iUnion_eq_univ_iff.mp (C.occurrence_cover pure) p
      exact mem_iUnion₂.mpr ⟨j,fun eq => hp ((show j = i from eq) ▸ hj),hj⟩
    · intro hp hi
      obtain ⟨j,ji,hj⟩ := mem_iUnion₂.mp hp
      exact Set.disjoint_left.mp (C.disjoint_occurrences ji) hj hi
  exact ⟨closed i,isClosed_compl_iff.mp (comp ▸
    (Set.toFinite _).isClosed_biUnion fun j _ => closed j)⟩

/-- The graph labels are exactly the topological connected components of the
ordered double-point relation of the disk in its original plane coordinates. -/
theorem component_equiv (fin : K.faces.Finite)
    (pure : ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s)
    (two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z) :
    ∃ e : ConnectedComponents (planePairs c f) ≃ M.graph.ConnectedComponent,
      ∀ p i, e (ConnectedComponents.mk p) = i ↔ p ∈ C.occurrence i := by
  let := CrossingPair.finite K f fin
  let : Finite M.nodes := ((finite_range M.a).union (finite_range M.b)).to_subtype
  have conn (i) : IsConnected (C.occurrence i) := by
    have eq : C.occurrence i = range (M.record c (i := i)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨j,z,rfl⟩ := M.record_surjective c pure p
        obtain rfl : j = i := by
          by_contra ne
          exact Set.disjoint_left.mp (C.disjoint_occurrences ne) (C.record_occurs j z) hp
        exact ⟨z,rfl⟩
      · rintro ⟨z,rfl⟩
        exact C.record_occurs i z
    obtain ⟨P,_⟩ := M.project_curve c C fin two i
    have : ConnectedSpace (M.orderedCurve i) := P.connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp (C.circle i).isConnected_carrier)
    rw [eq]
    exact isConnected_range (M.continuous_record c i)
  let cl := C.clopen_occurrence pure
  let dis := C.disjoint_occurrences
  let full := C.occurrence_cover pure
  let e := ConnectedComponents.equivOfIsClopenOfIsConnected cl dis full conn
  have mark {p : planePairs c f} {i} (h : p ∈ C.occurrence i) : e (ConnectedComponents.mk p) = i :=
    ConnectedComponents.equivOfIsClopenOfIsConnected_mk cl dis full conn p h
  refine ⟨e,fun p i => ⟨fun eq => ?_,mark⟩⟩
  obtain ⟨j,hj⟩ := iUnion_eq_univ_iff.mp full p
  exact ((mark hj).symm.trans eq) ▸ hj

/-- The two orderings of any chosen polygon are isolated among all double points. -/
theorem isolated_pair [Finite M.graph.ConnectedComponent]
    (pure : ∀ x ∈ K.space, ∃ s ∈ K.faces, s.card = 3 ∧ x ∈ sourceHull s) (i : M.graph.ConnectedComponent) :
    IsClopen {p : planePairs c f | p.val.1.val ∈ (C.circle i).carrier ∨ p.val.2.val ∈ (C.circle i).carrier} := by
  let swap (p : planePairs c f) : planePairs c f := ⟨p.val.swap,p.2.1.symm,p.2.2.symm⟩
  have cs : Continuous swap := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  exact (C.clopen_occurrence pure i).union ((C.clopen_occurrence pure i).preimage cs)

end CurveRealization
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram
