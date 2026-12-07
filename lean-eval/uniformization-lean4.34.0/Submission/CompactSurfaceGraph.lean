/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in `Submission/ThirdParty/LeanPool/LICENSE`.
-/
import Submission.SurfaceComponentGraph

/-!
# Finite graph models for compact ambient C¹ surfaces with boundary

This is the absolute counterpart of `SurfaceComponentGraph`.  A boundary-regular finite
triangulation is rooted at an exposed boundary edge, collapsed to its retained one-skeleton, and
identified with an explicit finite quiver realization.  Consequently its fundamental group at
every basepoint is a finite-rank free group.
-/

open scoped Manifold ContinuousMap
open Set Function
open LeanEval.Geometry
open LeanEval.Topology.ClassificationOfSurfaces
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily
open FiniteGraphFreeGroup

namespace Submission.AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X]
  (K : AmbientC1CompactSurface X)

/-- A boundary-regular Radó triangulation of the whole compact surface. -/
noncomputable def boundaryRegularTriangulation :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    BoundaryRegularTriangulation.Data K.carrier := by
  dsimp only
  let _ : CompactSpace K.carrier :=
    isCompact_iff_compactSpace.mp K.isCompact_carrier
  let _ : ConnectedSpace K.carrier :=
    Subtype.connectedSpace K.isConnected_carrier
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace 2) 1 K.carrier :=
    K.isManifold_one_carrierC1
  exact BoundaryRegularTriangulation.choice K.carrier

/-- A nonempty ambient frontier supplies a valence-one triangulation edge. -/
theorem exists_boundary_root_edge
    (hfrontier : (frontier K.carrier).Nonempty) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    let D := K.boundaryRegularTriangulation
    ∃ t ∈ D.triangulation.faces, ∃ e : Finset D.triangulation.Vertex,
      e ⊆ t ∧ e.card = 2 ∧
        (D.triangulation.faces.filter fun u => e ⊆ u).card = 1 := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let D := K.boundaryRegularTriangulation
  let T := D.triangulation
  obtain ⟨p, hpFrontier⟩ := hfrontier
  let pBoundary : frontier K.carrier := ⟨p, hpFrontier⟩
  let c : ConnectedComponents (frontier K.carrier) :=
    ConnectedComponents.mk pBoundary
  let vertexAmbient : T.toIntrinsic.UsedVertex → X := fun v =>
    (T.embed (T.toIntrinsic.vertexPoint v)).1
  obtain ⟨z, hzNotVertex⟩ :=
    K.exists_boundaryComponent_point_not_in_finite_range c vertexAmbient
  let yX : X := K.boundaryComponentInclusion c z
  have hyFrontier : yX ∈ frontier K.carrier := by
    exact AmbientBoundaryComponent.subset_frontier c
      (by
        rw [← K.range_boundaryComponentInclusion c]
        exact mem_range_self z)
  have hyCarrier : yX ∈ K.carrier :=
    K.isCompact_carrier.isClosed.frontier_subset hyFrontier
  let y : K.carrier := ⟨yX, hyCarrier⟩
  have hyNotVertex (v : T.toIntrinsic.UsedVertex) :
      y ≠ T.embed (T.toIntrinsic.vertexPoint v) := by
    intro hy
    apply hzNotVertex
    refine ⟨v, ?_⟩
    change vertexAmbient v = yX
    exact (congrArg Subtype.val hy).symm
  have hySupport : y ∈ T.support := by
    rw [D.covers]
    exact mem_univ y
  change y ∈ Set.range T.embed at hySupport
  obtain ⟨x, hxy⟩ := hySupport
  obtain ⟨t, ht, hxt⟩ := x.2.2
  have hxtCarrier : x ∈ T.toIntrinsic.faceCarrier t := hxt
  obtain ⟨b, hbt, hbcard, hbregular⟩ :=
    D.boundary_facewise_regular t ht
  have hyBoundary :
      (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint y :=
    (Submission.BoundaryRegularTriangulation.AmbientC1HalfPlaneAtlas.isBoundaryPoint_iff_ambient_frontier
      K.halfPlaneAtlas y).mpr hyFrontier
  have hxBoundary :
      T.embed x ∈ (modelWithCornersEuclideanHalfSpace 2).boundary K.carrier := by
    rw [hxy]
    exact hyBoundary
  have hxb : x ∈ T.toIntrinsic.faceCarrier b :=
    (hbregular x hxtCarrier).mp hxBoundary
  have hbTwo : b.card = 2 := by
    by_contra hne
    have hbleOne : b.card ≤ 1 := by omega
    obtain ⟨v, hxv⟩ :=
      T.toIntrinsic.exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
        ⟨t, ht⟩ hbt hbleOne hxb
    apply hyNotVertex v
    rw [← hxy, hxv]
  have hbIncidence :
      (T.faces.filter fun u => b ⊆ u).card = 1 :=
    incident_faces_card_eq_one_of_boundary_face T D.edge_valence_le_two
      ht hbt hbTwo hbregular
  exact ⟨t, ht, b, hbt, hbTwo, hbIncidence⟩

/-- The rooted collapse datum for a compact surface with nonempty boundary. -/
noncomputable def collapseData
    (hfrontier : (frontier K.carrier).Nonempty) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    let R := K.boundaryRegularTriangulation
    RootedCollapseData R.triangulation.faces := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let R := K.boundaryRegularTriangulation
  let T := R.triangulation
  have hw := K.exists_boundary_root_edge hfrontier
  let t := Classical.choose hw
  have htspec := Classical.choose_spec hw
  have ht : t ∈ T.faces := htspec.1
  let e := Classical.choose htspec.2
  have hespec := Classical.choose_spec htspec.2
  exact {
    root := ⟨t, ht⟩
    rootEdge := e
    face_card := T.faces_card
    rootEdge_card := hespec.2.1
    rootEdge_subset := hespec.1
    rootEdge_incidence := hespec.2.2
    edge_valence := R.edge_valence_le_two
    dual_connected := R.dual_connected }

/-- The finite triangulation realization is homeomorphic to the compact surface. -/
noncomputable def triangulationHomeomorph :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    let R := K.boundaryRegularTriangulation
    R.triangulation.toIntrinsic.realization ≃ₜ K.carrier := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let R := K.boundaryRegularTriangulation
  exact R.triangulation.isEmbedding.toHomeomorphOfSurjective
    (Set.range_eq_univ.mp R.covers)

/-- The terminal graph is connected. -/
theorem collapseTerminal_connectedSpace
    (hfrontier : (frontier K.carrier).Nonempty) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    let C := K.collapseData hfrontier
    ConnectedSpace C.TerminalStage := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let C := K.collapseData hfrontier
  let surfaceHomeomorph : C.stage 0 ≃ₜ K.carrier :=
    C.stageZeroHomeomorph.trans K.triangulationHomeomorph
  let _ : ConnectedSpace K.carrier :=
    Subtype.connectedSpace K.isConnected_carrier
  let _ : ConnectedSpace (C.stage 0) :=
    surfaceHomeomorph.connectedSpace_iff.mpr inferInstance
  exact C.terminalHomotopyEquiv_surjective.connectedSpace
    C.terminalHomotopyEquiv.continuous

/-- The retained terminal quiver is weakly connected. -/
theorem collapseTerminal_weaklyConnected
    (hfrontier : (frontier K.carrier).Nonempty) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    let C := K.collapseData hfrontier
    WeaklyConnected C.TerminalVertex := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let C := K.collapseData hfrontier
  let _ : ConnectedSpace C.TerminalStage :=
    K.collapseTerminal_connectedSpace hfrontier
  exact C.terminalWeaklyConnected

/-- The compact surface is homotopy equivalent to its explicit finite graph. -/
noncomputable def graphHomotopyEquiv
    (hfrontier : (frontier K.carrier).Nonempty) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    let C := K.collapseData hfrontier
    K.carrier ≃ₕ graphRealization C.TerminalVertex := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let C := K.collapseData hfrontier
  let surfaceHomeomorph : C.stage 0 ≃ₜ K.carrier :=
    C.stageZeroHomeomorph.trans K.triangulationHomeomorph
  exact surfaceHomeomorph.symm.toHomotopyEquiv |>.trans
    C.terminalHomotopyEquiv |>.trans
      C.terminalGraphHomeomorph.symm.toHomotopyEquiv

/-- The compact surface's fundamental group is explicitly finite-rank free. -/
noncomputable def fundamentalGroupEquivFree
    (hfrontier : (frontier K.carrier).Nonempty) (x : K.carrier) :
    let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
      K.chartedSpaceCarrierC1
    let C := K.collapseData hfrontier
    _root_.FundamentalGroup K.carrier x ≃*
      FreeGroup (Fin (cycleRank (V := C.TerminalVertex))) := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let C := K.collapseData hfrontier
  let _ : WeaklyConnected C.TerminalVertex :=
    K.collapseTerminal_weaklyConnected hfrontier
  let e := K.graphHomotopyEquiv hfrontier
  let _ : PathConnectedSpace (graphRealization C.TerminalVertex) :=
    graphRealization_pathConnected C.terminalBaseVertex
  exact (Submission.FundamentalGroup.homotopyEquivMulEquiv e x).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (e x) (graphVertex C.terminalBaseVertex)).trans
        (graphTopologicalFundamentalGroupEquiv C.terminalBaseVertex))

/-- Every compact connected ambient C¹ surface with nonempty boundary has free fundamental
group. -/
theorem fundamentalGroup_isFreeGroup
    (hfrontier : (frontier K.carrier).Nonempty) (x : K.carrier) :
    IsFreeGroup (_root_.FundamentalGroup K.carrier x) :=
  (FreeGroupBasis.ofRepr (K.fundamentalGroupEquivFree hfrontier x)).isFreeGroup

end Submission.AmbientC1CompactSurface
