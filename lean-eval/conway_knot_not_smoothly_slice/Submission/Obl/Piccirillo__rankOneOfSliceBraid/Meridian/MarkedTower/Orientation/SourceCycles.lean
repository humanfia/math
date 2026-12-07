-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/SourceCycles.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/SourceCycles.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/SourceCycles.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.PlacedDiagram
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.DeckCircles

/-! Ordered double curves of a marked disk in a two-sheeted tower: the physical
normal orientations reverse under exchange, so no component polygon is its own
partner. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory Matrix
open scoped Matrix
open PlanarCoordinates

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}

namespace CrossingDiagram
variable (M : CrossingDiagram K f) (c : PlanarCoordinates K) [Fintype K.vertices] (q : Y → R3)

structure SignedTraversal where
  next : Equiv.Perm M.nodes
  adjacent : ∀ u v, M.graph.Adj u v ↔ next u = v ∨ next v = u
  exchange_next : ∀ v, M.exchange (next v) = next.symm (M.exchange v)
  distinct : ∀ v, M.graph.connectedComponentMk v ≠ M.graph.connectedComponentMk (M.exchange v)
  displacement : ∀ v, ∃ e : CrossingPair K f, M.Traverses e v.val (next v).val ∧ ∃ r : ℝ, 0 < r ∧
    physicalCoordinates (q (f (next v).val.1)) - physicalCoordinates (q (f v.val.1)) =
      r • (orientedNormal (physicalFace c.planeMesh (fun i : K.vertices => q (f i)) (facePair c e).1) ⨯₃
        orientedNormal (physicalFace c.planeMesh (fun i : K.vertices => q (f i)) (facePair c e).2))

/-- A clean-rimmed disk in relative affine general position has coherently
oriented polygonal double curves, with the deck partner on a distinct component. -/
theorem signed_traversal (H : ImmersedFaces K (q ∘ f)) (gen : RegularCrossings K f (q ∘ f))
    (fin : K.faces.Finite) (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space)) :
    Nonempty (M.SignedTraversal c q) := by
  let D := M.placed c q H gen
  have stars := M.two_at_node c q H gen fin reg clean
  obtain ⟨next,which,reverse,direction⟩ := D.signed_successor stars M.exchangePerm CrossingPair.swap
    (fun x => congrArg q (M.valid_node x).2.2.2.symm) (fun _ => rfl)
    (fun e => (M.swapped_label (e := e) rfl).symm)
  have toGraph {a b : M.nodes} (h : D.Directed true a b) : M.graph.Adj a b := by
    obtain ⟨e,walk,_⟩ := h
    exact ⟨e,Set.pair_eq_pair_iff.mpr walk⟩
  have adj (u v : M.nodes) : M.graph.Adj u v ↔ next u = v ∨ next v = u := by
    constructor
    · rintro ⟨e,h⟩
      have walk : D.Across e u v := Set.pair_eq_pair_iff.mp h
      rcases lt_or_gt_of_ne (D.weight_ne (stars u) walk) with neg|pos
      · apply Or.inr ((which _ _).mpr ⟨e,D.flip walk,?_⟩)
        change 0 < D.weight e v u
        rwa [D.weight_reverse,neg_pos]
      · exact Or.inl ((which _ _).mpr ⟨e,walk,pos⟩)
    · exact fun h => h.elim (fun fwd => toGraph ((which _ _).mp fwd))
        (fun back => (toGraph ((which _ _).mp back)).symm)
  have rm (v : M.nodes) : ¬ next.SameCycle v (M.exchange v) :=
    PolygonClocks.Meridian.exchanged_double_curves_distinct next M.exchangePerm (fun x => x.val)
      (fun _ => rfl) reverse (fun x => (M.valid_node x).2.2.1) (fun x => M.midpoint_ne ((adj _ _).mpr (Or.inl rfl))) v
  have path {a b : M.nodes} (walk : Relation.ReflTransGen M.graph.Adj a b) : next.SameCycle a b := by
    induction walk with
    | refl => exact Equiv.Perm.SameCycle.refl ..
    | tail w h ih =>
      rcases (adj _ _).mp h with along|against
      · exact along ▸ ih.apply_right
      · rw [← against] at ih
        exact ih.of_apply_right
  refine ⟨⟨next,adj,reverse,?_,?_⟩⟩
  · intro v eq
    apply rm v
    exact path ((M.graph.reachable_iff_reflTransGen _ _).mp (SimpleGraph.ConnectedComponent.eq.mp eq))
  · intro v
    obtain ⟨e,ac,amount⟩ := direction v
    exact ⟨e,ac.elim (fun h => Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
      (fun h => Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩),amount⟩

end CrossingDiagram
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
