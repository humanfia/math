-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/SourceFootprint.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/SourceFootprint.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/SourceFootprint.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.SourceCycles

/-! The original source triangles met by a labelled edge of a double curve. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory
open PlanarCoordinates

noncomputable section

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}
variable {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}
namespace SignedTraversal
variable (S : M.SignedTraversal c q)

/-- The crossing pair carrying the positively traversed edge from this node. -/
def edgeAt (v : M.nodes) : CrossingPair K f := M.label ((S.adjacent v (S.next v)).mpr (Or.inl rfl))

theorem edge_ends (v : M.nodes) :
    ({v,S.next v} : Set M.nodes) = {M.firstNode (S.edgeAt v),M.lastNode (S.edgeAt v)} := M.label_spec _

theorem edge_traverses (v : M.nodes) : M.Traverses (S.edgeAt v) v.val (S.next v).val := by
  rcases Set.pair_eq_pair_iff.mp (S.edge_ends v) with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩
  · exact Or.inr ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩

theorem edge_unique {v : M.nodes} {e : CrossingPair K f} (walk : M.Traverses e v.val (S.next v).val) :
    S.edgeAt v = e := by
  apply M.unique_edge_labels ((S.edge_ends v).symm.trans ?_)
  exact Set.pair_eq_pair_iff.mpr (walk.elim
    (fun h => Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
    (fun h => Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩))

theorem incident_labels {e : CrossingPair K f} (v : M.nodes) (endpt : v.val = M.a e ∨ v.val = M.b e) :
    e = S.edgeAt v ∨ e = S.edgeAt (S.next.symm v) := by
  have adj : M.graph.Adj (M.firstNode e) (M.lastNode e) := ⟨e,rfl⟩
  have classify (x y : M.nodes) (ends : M.Traverses e x.val y.val) (step : S.next x = y) :
      e = S.edgeAt x ∧ e = S.edgeAt (S.next.symm y) := by
    subst y
    simpa using And.intro (S.edge_unique ends).symm (S.edge_unique ends).symm
  have wherev : v = M.firstNode e ∨ v = M.lastNode e := endpt.imp Subtype.ext Subtype.ext
  rcases (S.adjacent _ _).mp adj with fwd|back
  · obtain ⟨a,b⟩ := classify _ _ (Or.inl ⟨rfl,rfl⟩) fwd
    exact wherev.elim (fun h => Or.inl (h ▸ a)) (fun h => Or.inr (h ▸ b))
  · obtain ⟨a,b⟩ := classify _ _ (Or.inr ⟨rfl,rfl⟩) back
    exact wherev.elim (fun h => Or.inr (h ▸ b)) (fun h => Or.inl (h ▸ a))

/-- The triangles on this edge and its two immediate neighbors, labelled in the
original source mesh before projecting to the covering manifold. -/
def Nearby (v : M.nodes) (u : Finset R3) : Prop :=
  ∃ w : M.nodes, (w = v ∨ w = S.next.symm v ∨ w = S.next v) ∧
    (u = (S.edgeAt w).s ∨ u = (S.edgeAt w).t)

theorem meeting_labels {v : M.nodes} {k : CrossingPair K f} {z : R3 × R3}
    (he : z ∈ orderedFacePoints f (S.edgeAt v).s (S.edgeAt v).t)
    (hk : z ∈ orderedFacePoints f k.s k.t) :
    ∃ w : M.nodes, (w = v ∨ w = S.next.symm v ∨ w = S.next v) ∧ k = S.edgeAt w := by
  classical
  by_cases equal : S.edgeAt v = k
  · exact ⟨v,Or.inl rfl,equal.symm⟩
  obtain ⟨at₁,at₂⟩ := M.meets_at_ends equal (M.points _ ▸ he) (M.points _ ▸ hk)
  have atv : z = v.val ∨ z = (S.next v).val := by
    rcases S.edge_traverses v with ⟨a,b⟩|⟨a,b⟩
    · exact at₁.imp (·.trans a.symm) (·.trans b.symm)
    · exact at₁.symm.imp (·.trans a.symm) (·.trans b.symm)
  rcases atv with rfl|rfl
  · rcases S.incident_labels v at₂ with same|prev
    · exact ⟨v,Or.inl rfl,same⟩
    · exact ⟨_,Or.inr (Or.inl rfl),prev⟩
  · rcases S.incident_labels (S.next v) at₂ with after|same
    · exact ⟨_,Or.inr (Or.inr rfl),after⟩
    · exact ⟨v,Or.inl rfl,by simpa using same⟩

/-- No triangle beyond the current and the two adjacent face pairs can meet the
lifted physical core. It suffices that the actual covering projection of the
embedded source disk has fibers of size at most two. -/
theorem nearby_of_core (two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space,
    f x = f y → f x = f z → x = y ∨ x = z ∨ y = z)
    {v : M.nodes} {u : Finset R3} (hu : u ∈ K.faces) (tri : u.card = 3)
    {x : R3} (hx : x ∈ sourceHull u) {z : R3 × R3}
    (hz : z ∈ orderedFacePoints f (S.edgeAt v).s (S.edgeAt v).t) (eq : f x = f z.1) : S.Nearby v u := by
  let e := S.edgeAt v
  obtain ⟨h₁,h₂,diff,partner⟩ := hz
  have choices := two x (K.convexHull_subset_space hu hx) z.1 (K.convexHull_subset_space e.hs h₁)
    z.2 (K.convexHull_subset_space e.ht h₂) eq (eq.trans partner)
  rcases choices with rfl|rfl|bad
  · let k : CrossingPair K f := ⟨u,e.t,hu,e.ht,tri,e.tc,z,hx,h₂,diff,partner⟩
    obtain ⟨w,near,id⟩ := S.meeting_labels (v := v) (k := k) ⟨h₁,h₂,diff,partner⟩ ⟨hx,h₂,diff,partner⟩
    exact ⟨w,near,Or.inl (congrArg CrossingPair.s id)⟩
  · let k : CrossingPair K f := ⟨e.s,u,e.hs,hu,e.sc,tri,z,h₁,hx,diff,partner⟩
    obtain ⟨w,near,id⟩ := S.meeting_labels (v := v) (k := k) ⟨h₁,h₂,diff,partner⟩ ⟨h₁,hx,diff,partner⟩
    exact ⟨w,near,Or.inr (congrArg CrossingPair.t id)⟩
  · exact (diff bad).elim

end SignedTraversal
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram
