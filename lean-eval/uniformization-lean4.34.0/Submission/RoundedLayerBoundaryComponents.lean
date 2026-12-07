import Submission.RoundedSurfaceLayer
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homeomorph.Lemmas

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set

noncomputable section

namespace AmbientC1SurfaceLayer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  (K L : AmbientC1CompactSurface X)

/-- The incoming part of the boundary of a compact layer, viewed inside the layer-boundary
subtype. -/
def incomingBoundaryPiece :
    Set (frontier (ambientC1SurfaceLayer K L)) :=
  {p | p.1 ∈ frontier K.carrier}

/-- The outgoing part of the boundary of a compact layer, viewed inside the layer-boundary
subtype. -/
def outgoingBoundaryPiece :
    Set (frontier (ambientC1SurfaceLayer K L)) :=
  {p | p.1 ∈ frontier L.carrier}

theorem incoming_frontier_subset_layer_frontier
    (hKL : K.carrier ⊆ interior L.carrier) :
    frontier K.carrier ⊆ frontier (ambientC1SurfaceLayer K L) := by
  rw [frontier_eq_union K L hKL]
  exact subset_union_left

theorem outgoing_frontier_subset_layer_frontier
    (hKL : K.carrier ⊆ interior L.carrier) :
    frontier L.carrier ⊆ frontier (ambientC1SurfaceLayer K L) := by
  rw [frontier_eq_union K L hKL]
  exact subset_union_right

omit [T2Space X] in
theorem incomingBoundaryPiece_isClosed :
    IsClosed (incomingBoundaryPiece K L) :=
  isClosed_frontier.preimage continuous_subtype_val

omit [T2Space X] in
theorem outgoingBoundaryPiece_isClosed :
    IsClosed (outgoingBoundaryPiece K L) :=
  isClosed_frontier.preimage continuous_subtype_val

theorem incomingBoundaryPiece_compl
    (hKL : K.carrier ⊆ interior L.carrier) :
    (incomingBoundaryPiece K L)ᶜ = outgoingBoundaryPiece K L := by
  ext p
  have hpUnion : p.1 ∈ frontier K.carrier ∪ frontier L.carrier := by
    rw [← frontier_eq_union K L hKL]
    exact p.2
  have hpDisjoint := disjoint_frontiers K L hKL
  constructor
  · intro hp
    have hpNotInner : p.1 ∉ frontier K.carrier := by
      simpa only [incomingBoundaryPiece, mem_compl_iff, Set.mem_ofPred_eq] using hp
    exact hpUnion.resolve_left hpNotInner
  · intro hpOuter hpInner
    exact Set.disjoint_left.mp hpDisjoint hpInner hpOuter

theorem outgoingBoundaryPiece_compl
    (hKL : K.carrier ⊆ interior L.carrier) :
    (outgoingBoundaryPiece K L)ᶜ = incomingBoundaryPiece K L := by
  rw [← incomingBoundaryPiece_compl K L hKL]
  exact compl_compl _

/-- Both stage frontiers are clopen in the boundary of the compact layer. -/
theorem incomingBoundaryPiece_isClopen
    (hKL : K.carrier ⊆ interior L.carrier) :
    IsClopen (incomingBoundaryPiece K L) := by
  refine ⟨incomingBoundaryPiece_isClosed K L, ?_⟩
  rw [← isClosed_compl_iff, incomingBoundaryPiece_compl K L hKL]
  exact outgoingBoundaryPiece_isClosed K L

theorem outgoingBoundaryPiece_isClopen
    (hKL : K.carrier ⊆ interior L.carrier) :
    IsClopen (outgoingBoundaryPiece K L) := by
  refine ⟨outgoingBoundaryPiece_isClosed K L, ?_⟩
  rw [← isClosed_compl_iff, outgoingBoundaryPiece_compl K L hKL]
  exact incomingBoundaryPiece_isClosed K L

/-- The incoming stage frontier is exactly a union of connected components of the layer
boundary. -/
theorem incoming_frontier_biUnion_connectedComponentIn
    (hKL : K.carrier ⊆ interior L.carrier) :
    frontier K.carrier =
      ⋃ p ∈ frontier K.carrier,
        connectedComponentIn (frontier (ambientC1SurfaceLayer K L)) p := by
  apply IsClopen.biUnion_connectedComponentIn
      (u := frontier K.carrier)
      (v := frontier (ambientC1SurfaceLayer K L))
  · change IsClopen (incomingBoundaryPiece K L)
    exact incomingBoundaryPiece_isClopen K L hKL
  · exact incoming_frontier_subset_layer_frontier K L hKL

/-- The outgoing stage frontier is exactly a union of connected components of the layer
boundary. -/
theorem outgoing_frontier_biUnion_connectedComponentIn
    (hKL : K.carrier ⊆ interior L.carrier) :
    frontier L.carrier =
      ⋃ p ∈ frontier L.carrier,
        connectedComponentIn (frontier (ambientC1SurfaceLayer K L)) p := by
  apply IsClopen.biUnion_connectedComponentIn
      (u := frontier L.carrier)
      (v := frontier (ambientC1SurfaceLayer K L))
  · change IsClopen (outgoingBoundaryPiece K L)
    exact outgoingBoundaryPiece_isClopen K L hKL
  · exact outgoing_frontier_subset_layer_frontier K L hKL

/-- The two clopen sides as a finite indexing family. -/
def boundaryPiece (b : Bool) :
    Set (frontier (ambientC1SurfaceLayer K L)) :=
  if b then outgoingBoundaryPiece K L else incomingBoundaryPiece K L

theorem boundaryPiece_isClopen
    (hKL : K.carrier ⊆ interior L.carrier) (b : Bool) :
    IsClopen (boundaryPiece K L b) := by
  cases b with
  | false => exact incomingBoundaryPiece_isClopen K L hKL
  | true => exact outgoingBoundaryPiece_isClopen K L hKL

theorem boundaryPiece_pairwiseDisjoint
    (hKL : K.carrier ⊆ interior L.carrier) :
    Pairwise (Function.onFun Disjoint (boundaryPiece K L)) := by
  have hio : Disjoint (incomingBoundaryPiece K L)
      (outgoingBoundaryPiece K L) := by
    rw [Set.disjoint_left]
    intro p hpIn hpOut
    exact Set.disjoint_left.mp (disjoint_frontiers K L hKL) hpIn hpOut
  intro b c hbc
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact hio
  · exact hio.symm
  · exact (hbc rfl).elim

theorem iUnion_boundaryPiece_eq_univ
    (hKL : K.carrier ⊆ interior L.carrier) :
    ⋃ b : Bool, boundaryPiece K L b = Set.univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  have hp : p.1 ∈ frontier K.carrier ∪ frontier L.carrier := by
    rw [← frontier_eq_union K L hKL]
    exact p.2
  rcases hp with hp | hp
  · exact ⟨false, hp⟩
  · exact ⟨true, hp⟩

/-- Connected components of the layer boundary split canonically and bijectively into incoming
and outgoing components.  This is the component-level `A ⊎ B` interface used by relative
triangulation. -/
noncomputable def boundaryComponentsEquivSides
    (hKL : K.carrier ⊆ interior L.carrier) :
    ConnectedComponents (frontier (ambientC1SurfaceLayer K L)) ≃
      Σ b : Bool, ConnectedComponents (boundaryPiece K L b) :=
  ConnectedComponents.equivOfIsClopen
    (boundaryPiece_isClopen K L hKL)
    (boundaryPiece_pairwiseDisjoint K L hKL)
    (iUnion_boundaryPiece_eq_univ K L hKL)

end AmbientC1SurfaceLayer

end

end Submission
