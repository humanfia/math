-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/ComponentWindow.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/ComponentWindow.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/ComponentWindow.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.ComponentTubes
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.SourceNeighborhood

/-! Isolating each planar occurrence of a lifted double polygon, and
identifying every preimage of its physical core. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets hiding Plane

open Set Function Geometry LeanEval.KnotTheory Filter Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open PlanarCoordinates PolygonClocks.Meridian SpatialPrism

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : R3 → Y} {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}
    {S : M.SignedTraversal c q}

structure Window (R : M.CurveRealization c) (i : M.graph.ConnectedComponent) (side : Bool) where
  region : Set Plane
  isOpen : IsOpen region
  contains : (R.circle (sideComponent M side i)).carrier ⊆ region
  interior : region ⊆ interior (c.project '' K.space)
  injective : InjOn (f ∘ c.lift) region
  continuous : ContinuousOn (f ∘ c.lift) region
  avoids : Disjoint (closure region) (R.circle (sideComponent M (!side) i)).carrier

def Window.restrict {R : M.CurveRealization c} {i : M.graph.ConnectedComponent} {side : Bool} (W : Window R i side)
    {V : Set Plane} (op : IsOpen V) (contains : (R.circle (sideComponent M side i)).carrier ⊆ V) (sub : V ⊆ W.region) :
    Window R i side :=
  ⟨V,op,contains,sub.trans W.interior,W.injective.mono sub,W.continuous.mono sub,W.avoids.mono_left (closure_mono sub)⟩

namespace Cells
variable (C : S.Cells) (H : ImmersedFaces K (q ∘ f)) (cf : ContinuousOn f K.space)
variable (R : M.CurveRealization c) (two : AtMostTwo K f)
include C H cf R two

theorem window (fin : K.faces.Finite) (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y →
      c.project x ∈ interior (c.project '' K.space)) (i : M.graph.ConnectedComponent) (side : Bool) :
    Nonempty (Window R i side) := by
  let j := sideComponent M side i
  let k := sideComponent M (!side) i
  have ne : j ≠ k := by
    cases side
    · exact (S.component_distinct i).symm
    · exact S.component_distinct i
  have inside : (R.circle j).carrier ⊆ interior (c.project '' K.space) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (Set.ext_iff.mp (carrier_image R side i) _).mp hx
    obtain ⟨a,b,diff,eq⟩ := M.valid_ordered hz
    cases side
    · exact clean _ b _ a diff.symm eq.symm
    · exact clean _ a _ b diff eq
  obtain ⟨mark,param⟩ := C.polygon_mark H cf fin R two i side
  have inject : InjOn (f ∘ c.lift) (R.circle j).carrier := by
    intro a ha b hb eq
    exact congrArg Subtype.val (mark.injective (Subtype.ext ((param ⟨a,ha⟩).trans (eq.trans (param ⟨b,hb⟩).symm))))
  obtain ⟨U,oU,jU,Uin,injU,cU⟩ := c.embedded_neighborhood H cf (R.circle j).isCompact_carrier inside inject
  obtain ⟨V,oV,jV,clear⟩ := normal_exists_closure_subset (R.circle j).isCompact_carrier.isClosed
    (R.circle k).isCompact_carrier.isClosed.isOpen_compl (Set.disjoint_left.mp (R.disjoint ne))
  exact ⟨⟨U ∩ V,oU.inter oV,subset_inter jU jV,inter_subset_left.trans Uin,injU.mono inter_subset_left,
    cU.mono inter_subset_left,Set.disjoint_left.mpr (fun _ h => clear (closure_mono inter_subset_right h))⟩⟩

theorem paired_windows (fin : K.faces.Finite) (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y →
      c.project x ∈ interior (c.project '' K.space)) (i : M.graph.ConnectedComponent) :
    ∃ W : (s : Bool) → Window R i s, Disjoint (W true).region (W false).region := by
  obtain ⟨U⟩ := C.window H cf R two fin clean i true
  obtain ⟨V⟩ := C.window H cf R two fin clean i false
  have away : (R.circle (sideComponent M false i)).carrier ⊆ (closure U.region)ᶜ :=
    Set.disjoint_left.mp U.avoids.symm
  let V' := V.restrict (V.isOpen.inter isClosed_closure.isOpen_compl) (subset_inter V.contains away) inter_subset_left
  let W (s : Bool) : Window R i s := by cases s <;> first | exact V' | exact U
  refine ⟨W,?_⟩
  exact Set.disjoint_left.mpr fun x (hx : x ∈ U.region) (hy : x ∈ V.region ∩ (closure U.region)ᶜ) => hy.2 (subset_closure hx)

omit [T2Space Y] in
/-- The two parameter polygons exhaust the entire fiber of the image core in
the disk. This also identifies which source points must be left out of smaller
tube neighborhoods. -/
theorem core_fibers (i : M.graph.ConnectedComponent) {x : R3} (hx : x ∈ K.space) :
    f x ∈ C.componentCore H cf i ↔ c.project x ∈ (R.circle i).carrier ∪ (R.circle (M.componentExchange i)).carrier := by
  rw [C.core_image H cf i]
  constructor
  · rintro ⟨z,hz,eq⟩
    obtain ⟨a,b,diff,same⟩ := M.valid_ordered hz
    rcases two x hx z.1 a z.2 b eq.symm (eq.symm.trans same) with h|h|h
    · exact Or.inl ((Set.ext_iff.mp (carrier_image R true i) _).mpr ⟨z,hz,congrArg c.project h.symm⟩)
    · exact Or.inr ((Set.ext_iff.mp (carrier_image R false i) _).mpr ⟨z,hz,congrArg c.project h.symm⟩)
    · exact (diff h).elim
  · rintro (h|h)
    · obtain ⟨z,hz,eq⟩ := (Set.ext_iff.mp (carrier_image R true i) _).mp h
      exact ⟨z,hz,congrArg f (c.left.injOn (M.valid_ordered hz).1 hx eq)⟩
    · obtain ⟨z,hz,eq⟩ := (Set.ext_iff.mp (carrier_image R false i) _).mp h
      have valid := M.valid_ordered hz
      exact ⟨z,hz,valid.2.2.2.trans (congrArg f (c.left.injOn valid.2.1 hx eq))⟩

/-- In the actual prisms restricted to this component, every source point of
the chosen open window lies on its marked axis. -/
theorem window_axes (fin : K.faces.Finite) (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (A : ∀ v, ArcChart (C.arc H cf v)) {i : M.graph.ConnectedComponent} {side : Bool} (W : Window R i side) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (v : i) (x : Plane), x ∈ W.region → ∀ p : PrismCoordinates,
      inBox ε p → f (c.lift x) = (A v.val).liftCell ε p → (if side then p.1.2 else p.1.1) = 0 := by
  let Z := c.project ⁻¹' closure W.region
  have cl : IsClosed Z := isClosed_closure.preimage c.project.continuous_of_finiteDimensional
  filter_upwards [C.narrow_axes H cf A two fin reg side Z cl] with ε axes v x hx p hp eq
  have z := c.in_domain (interior_subset (W.interior hx))
  apply axes v.val _ (c.lift x) ⟨z.1,show c.project (c.lift x) ∈ closure W.region from (congrArg (· ∈ closure W.region) z.2).mpr (subset_closure hx)⟩ p hp eq
  intro t hz
  have mem := (S.ordered_points i _).mpr ⟨v,t,rfl⟩
  have opposite := (Set.ext_iff.mp (carrier_image R (!side) i) _).mpr (mem_image_of_mem _ mem)
  exact Set.disjoint_left.mp W.avoids hz opposite

end Cells
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal
