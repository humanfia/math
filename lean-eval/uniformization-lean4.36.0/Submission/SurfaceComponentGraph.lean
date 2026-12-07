/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in `Submission/ThirdParty/LeanPool/LICENSE`.
-/
import Submission.TerminalSurfaceGraph
import Submission.FundamentalGroupEquiv

/-!
# Finite graph models for connected compact layer components

The boundary-regular Radó triangulation of a connected layer component has an exposed edge on
the outgoing frontier.  Rooting the verified finite collapse at that edge gives a terminal
one-dimensional complex.  This file packages the resulting connected finite graph and the
homotopy equivalence from the original component to its graph realization.
-/

open scoped Manifold ContinuousMap
open Set Function
open LeanEval.Geometry
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily
open FiniteGraphFreeGroup

namespace LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData

variable {V : Type} [Fintype V] [DecidableEq V]
  {F : Finset (Finset V)}
  (D : _root_.LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData F)

/-- The zeroth collapse stage is canonically the whole intrinsic realization. -/
noncomputable def stageZeroHomeomorph :
    D.stage 0 ≃ₜ D.toIntrinsic.realization :=
  (Homeomorph.setCongr D.stage_zero).trans
    (Homeomorph.Set.univ D.toIntrinsic.realization)

@[simp]
theorem stageZeroHomeomorph_apply (z : D.stage 0) :
    D.stageZeroHomeomorph z = z.1 :=
  rfl

end LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData

namespace Submission.BoundaryRegularTriangulation

variable {S : Type*} [TopologicalSpace S]

/-- An exposed triangulation edge together with a geometric point certifying a prescribed
property of that edge.  Retaining the point is essential when proving that a relative collapse
rooted on the outgoing boundary leaves the disjoint incoming boundary fixed. -/
structure RootEdgeWitness (T : PartialTriangulation S) (P : S → Prop) where
  triangle : Finset T.Vertex
  triangle_mem : triangle ∈ T.faces
  edge : Finset T.Vertex
  edge_subset : edge ⊆ triangle
  edge_card : edge.card = 2
  edge_incidence : (T.faces.filter fun u => edge ⊆ u).card = 1
  point : T.toIntrinsic.realization
  point_mem_edge : point ∈ T.toIntrinsic.faceCarrier edge
  point_property : P (T.embed point)

end Submission.BoundaryRegularTriangulation

namespace Submission.AmbientC1SurfaceLayer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X]
  (K L : AmbientC1CompactSurface X)

/-- The selected outgoing root edge, including the point which certifies that it lies on the
outgoing stage frontier. -/
noncomputable def componentRootEdgeData
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let R := componentTriangulation K L hKL q
    BoundaryRegularTriangulation.RootEdgeWitness R.triangulation
      (fun z => z.1 ∈ frontier L.carrier) := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  have hw := exists_outgoing_boundary_root_edge K L hKL hKFull q
  let t := Classical.choose hw
  have htspec := Classical.choose_spec hw
  let e := Classical.choose htspec.2
  have hespec := Classical.choose_spec htspec.2
  let x := Classical.choose hespec.2.2.2
  have hxspec := Classical.choose_spec hespec.2.2.2
  exact {
    triangle := t
    triangle_mem := htspec.1
    edge := e
    edge_subset := hespec.1
    edge_card := hespec.2.1
    edge_incidence := hespec.2.2.1
    point := x
    point_mem_edge := hxspec.1
    point_property := hxspec.2 }

/-- The rooted finite-collapse datum belonging to a connected compact layer component.  The
root edge is chosen on the outgoing stage frontier, hence is genuinely exposed. -/
noncomputable def componentCollapseData
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let R := componentTriangulation K L hKL q
    RootedCollapseData R.triangulation.faces := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  let T := R.triangulation
  let W := componentRootEdgeData K L hKL hKFull q
  exact {
    root := ⟨W.triangle, W.triangle_mem⟩
    rootEdge := W.edge
    face_card := T.faces_card
    rootEdge_card := W.edge_card
    rootEdge_subset := W.edge_subset
    rootEdge_incidence := W.edge_incidence
    edge_valence := R.edge_valence_le_two
    dual_connected := R.dual_connected }

/-- The intrinsic realization of the selected triangulation is homeomorphic to the connected
layer component it covers. -/
noncomputable def componentTriangulationHomeomorph
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let R := componentTriangulation K L hKL q
    R.triangulation.toIntrinsic.realization ≃ₜ S.carrier := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  exact R.triangulation.isEmbedding.toHomeomorphOfSurjective
    (Set.range_eq_univ.mp R.covers)

/-- The terminal collapse stage of a connected component is connected.  This uses the literal
surjectivity of the composite retraction, not a general (and false) assertion that an arbitrary
homotopy-equivalence representative is surjective. -/
theorem componentCollapseTerminal_connectedSpace
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    ConnectedSpace C.TerminalStage := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let C := componentCollapseData K L hKL hKFull q
  let componentHomeomorph : C.stage 0 ≃ₜ S.carrier :=
    C.stageZeroHomeomorph.trans
      (componentTriangulationHomeomorph K L hKL q)
  let _ : ConnectedSpace S.carrier :=
    Subtype.connectedSpace S.isConnected_carrier
  let _ : ConnectedSpace (C.stage 0) :=
    componentHomeomorph.connectedSpace_iff.mpr inferInstance
  exact C.terminalHomotopyEquiv_surjective.connectedSpace
    C.terminalHomotopyEquiv.continuous

/-- The retained terminal quiver of a connected layer component is weakly connected. -/
theorem componentCollapseTerminal_weaklyConnected
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    FiniteGraphFreeGroup.WeaklyConnected C.TerminalVertex := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let C := componentCollapseData K L hKL hKFull q
  let _ : ConnectedSpace C.TerminalStage :=
    componentCollapseTerminal_connectedSpace K L hKL hKFull q
  exact C.terminalWeaklyConnected

/-- A connected compact layer component is homotopy equivalent to the realization of its
explicit finite retained-edge quiver. -/
noncomputable def componentGraphHomotopyEquiv
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    S.carrier ≃ₕ FiniteGraphFreeGroup.graphRealization C.TerminalVertex := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let C := componentCollapseData K L hKL hKFull q
  let componentHomeomorph : C.stage 0 ≃ₜ S.carrier :=
    C.stageZeroHomeomorph.trans
      (componentTriangulationHomeomorph K L hKL q)
  exact componentHomeomorph.symm.toHomotopyEquiv |>.trans
    C.terminalHomotopyEquiv |>.trans
      C.terminalGraphHomeomorph.symm.toHomotopyEquiv

/-- The fundamental group of a connected compact layer component, at an arbitrary basepoint,
is explicitly a finite-rank free group. -/
noncomputable def componentGraphFundamentalGroupEquiv
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L)
    (x : (componentSurface K L hKL q).carrier) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    _root_.FundamentalGroup S.carrier x ≃*
      FreeGroup (Fin (cycleRank (V := C.TerminalVertex))) := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let C := componentCollapseData K L hKL hKFull q
  let _ : WeaklyConnected C.TerminalVertex :=
    componentCollapseTerminal_weaklyConnected K L hKL hKFull q
  let e := componentGraphHomotopyEquiv K L hKL hKFull q
  let _ : PathConnectedSpace (graphRealization C.TerminalVertex) :=
    graphRealization_pathConnected C.terminalBaseVertex
  exact (Submission.FundamentalGroup.homotopyEquivMulEquiv e x).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (e x) (graphVertex C.terminalBaseVertex)).trans
        (graphTopologicalFundamentalGroupEquiv C.terminalBaseVertex))

/-- In particular, every connected compact layer component has free fundamental group. -/
theorem componentFundamentalGroup_isFreeGroup
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L)
    (x : (componentSurface K L hKL q).carrier) :
    IsFreeGroup (_root_.FundamentalGroup
      (componentSurface K L hKL q).carrier x) :=
  (FreeGroupBasis.ofRepr
    (componentGraphFundamentalGroupEquiv K L hKL hKFull q x)).isFreeGroup

end Submission.AmbientC1SurfaceLayer
