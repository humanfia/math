/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in `Submission/ThirdParty/LeanPool/LICENSE`.
-/
import Submission.SurfaceComponentGraph
import Submission.GraphRealizationMapping

noncomputable section


/-!
# Retractions between consecutive compact surface stages

The verified rooted collapse of each layer component is relative to its incoming boundary.  We
first prove that assertion literally: the only removed valence-one edge is the selected outgoing
root edge, while every other paired edge has valence two.  We then map the retained finite graph
into the preceding connected stage, fixing the incoming frontier, and paste these component maps
with the identity.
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

/-- Literal inclusion of any closed collapse stage into the zeroth stage. -/
def stageInclusionZero (n : ℕ) : D.stage n → D.stage 0 := fun x =>
  ⟨x.1, by rw [D.stage_zero]; exact mem_univ x.1⟩

theorem continuous_stageInclusionZero (n : ℕ) :
    Continuous (D.stageInclusionZero n) :=
  continuous_subtype_val.subtype_mk _

/-- The concrete composite collapse retraction fixes its target stage pointwise. -/
theorem stageHomotopyEquiv_stageInclusionZero
    (n : ℕ) (hn : n ≤ (collapseOrder D.root).length)
    (x : D.stage n) :
    D.stageHomotopyEquiv n hn (D.stageInclusionZero n x) = x := by
  induction n with
  | zero => exact Subtype.ext rfl
  | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn) (D.stepInclusion n x)
      change D.stepRetraction n (Nat.lt_of_succ_le hn)
          (D.stageHomotopyEquiv n (Nat.le_of_succ_le hn)
            (D.stageInclusionZero (n + 1) x)) = x
      have hzero : D.stageInclusionZero (n + 1) x =
          D.stageInclusionZero n (D.stepInclusion n x) :=
        Subtype.ext rfl
      rw [hzero, ih']
      exact D.stepRetraction_inclusion n (Nat.lt_of_succ_le hn) x

/-- The full finite collapse fixes every point already in its terminal stage. -/
  theorem terminalHomotopyEquiv_stageInclusionZero (x : D.TerminalStage) :
    D.terminalHomotopyEquiv
      (D.stageInclusionZero D.terminalIndex x) = x :=
  D.stageHomotopyEquiv_stageInclusionZero D.terminalIndex (le_refl _) x

end LeanEval.Topology.ClassificationOfSurfaces.TriangleFamily.RootedCollapseData

namespace Submission.AmbientC1SurfaceLayer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X]
  (K L : AmbientC1CompactSurface X)

/-- A boundary edge of a connected layer triangulation which contains one incoming point lies
entirely on the incoming side.  Connectedness of the edge interval and clopenness of the two
boundary sides prevent an edge from switching stage frontiers. -/
theorem boundaryEdge_lies_in_incoming
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let R := componentTriangulation K L hKL q
    ∀ (t : Finset R.triangulation.Vertex) (_ht : t ∈ R.triangulation.faces)
      (e : Finset R.triangulation.Vertex) (_het : e ⊆ t)
      (_hecard : e.card = 2)
      (_heregular : ∀ x : R.triangulation.toIntrinsic.realization,
        x ∈ R.triangulation.toIntrinsic.faceCarrier t →
          (R.triangulation.embed x ∈
              (modelWithCornersEuclideanHalfSpace 2).boundary S.carrier ↔
            x ∈ R.triangulation.toIntrinsic.faceCarrier e))
      (x : R.triangulation.toIntrinsic.realization)
      (_hxe : x ∈ R.triangulation.toIntrinsic.faceCarrier e)
      (_hxIncoming : (R.triangulation.embed x).1 ∈ frontier K.carrier)
      (z : R.triangulation.toIntrinsic.realization)
      (_hze : z ∈ R.triangulation.toIntrinsic.faceCarrier e),
      (R.triangulation.embed z).1 ∈ frontier K.carrier := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  intro t ht e het hecard heregular x hxe hxIncoming z hze
  let T := R.triangulation
  have heEdges : e ∈ T.toIntrinsic.edges := by
    rw [Moise.IntrinsicTwoComplex.edges, Finset.mem_biUnion]
    exact ⟨t, ht, Finset.mem_powersetCard.mpr ⟨het, hecard⟩⟩
  let E : T.toIntrinsic.Edge := ⟨e, heEdges⟩
  let edgeBoundaryMap : Set.Icc (0 : ℝ) 1 →
      frontier (ambientC1SurfaceLayer K L) := fun r => by
    let w := T.toIntrinsic.edgePath E r
    have hwEdge : w ∈ T.toIntrinsic.faceCarrier e := by
      rw [← T.toIntrinsic.range_edgePath E]
      exact ⟨r, rfl⟩
    have hwTriangle : w ∈ T.toIntrinsic.faceCarrier t := by
      intro v hvt
      exact hwEdge v (fun hve => hvt (het hve))
    have hwBoundary :
        T.embed w ∈ (modelWithCornersEuclideanHalfSpace 2).boundary S.carrier :=
      (heregular w hwTriangle).mpr hwEdge
    have hwSides :
        (T.embed w).1 ∈ frontier K.carrier ∨
          (T.embed w).1 ∈ frontier L.carrier :=
      (componentSurface_isBoundaryPoint_iff_frontiers K L hKL q (T.embed w)).mp
        hwBoundary
    exact ⟨(T.embed w).1, by
      rw [frontier_eq_union K L hKL]
      exact hwSides⟩
  have hedgeBoundaryMapContinuous : Continuous edgeBoundaryMap := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      (T.isEmbedding.continuous.comp (T.toIntrinsic.continuous_edgePath E))
  obtain ⟨rx, hrx⟩ := by
    have hxRange : x ∈ Set.range (T.toIntrinsic.edgePath E) := by
      rwa [T.toIntrinsic.range_edgePath E]
    exact hxRange
  obtain ⟨rz, hrz⟩ := by
    have hzRange : z ∈ Set.range (T.toIntrinsic.edgePath E) := by
      rwa [T.toIntrinsic.range_edgePath E]
    exact hzRange
  have hpre : IsPreconnected (Set.range edgeBoundaryMap) :=
    isPreconnected_range hedgeBoundaryMapContinuous
  have hmeet :
      (Set.range edgeBoundaryMap ∩ incomingBoundaryPiece K L).Nonempty := by
    refine ⟨edgeBoundaryMap rx, ⟨⟨rx, rfl⟩, ?_⟩⟩
    change (T.embed (T.toIntrinsic.edgePath E rx)).1 ∈ frontier K.carrier
    rw [hrx]
    exact hxIncoming
  have hside : Set.range edgeBoundaryMap ⊆ incomingBoundaryPiece K L :=
    hpre.subset_isClopen (incomingBoundaryPiece_isClopen K L hKL) hmeet
  have hzSide := hside ⟨rz, rfl⟩
  change (T.embed (T.toIntrinsic.edgePath E rz)).1 ∈ frontier K.carrier at hzSide
  rwa [hrz] at hzSide

/-- Every incoming triangulation boundary edge is distinct from the chosen outgoing root edge. -/
theorem incomingBoundaryEdge_ne_rootEdge
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let R := componentTriangulation K L hKL q
    let C := componentCollapseData K L hKL hKFull q
    ∀ (t : Finset R.triangulation.Vertex) (_ht : t ∈ R.triangulation.faces)
      (e : Finset R.triangulation.Vertex) (_het : e ⊆ t)
      (_hecard : e.card = 2)
      (_heregular : ∀ x : R.triangulation.toIntrinsic.realization,
        x ∈ R.triangulation.toIntrinsic.faceCarrier t →
          (R.triangulation.embed x ∈
              (modelWithCornersEuclideanHalfSpace 2).boundary S.carrier ↔
            x ∈ R.triangulation.toIntrinsic.faceCarrier e))
      (x : R.triangulation.toIntrinsic.realization)
      (_hxe : x ∈ R.triangulation.toIntrinsic.faceCarrier e)
      (_hxIncoming : (R.triangulation.embed x).1 ∈ frontier K.carrier),
      e ≠ C.rootEdge := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  let C := componentCollapseData K L hKL hKFull q
  intro t ht e het hecard heregular x hxe hxIncoming heRoot
  let W := componentRootEdgeData K L hKL hKFull q
  have hrootIncoming : (R.triangulation.embed W.point).1 ∈ frontier K.carrier := by
    apply boundaryEdge_lies_in_incoming K L hKL q
      t ht e het hecard heregular x hxe hxIncoming W.point
    change W.point ∈ R.triangulation.toIntrinsic.faceCarrier e
    rw [heRoot]
    exact W.point_mem_edge
  have hrootOutgoing : (R.triangulation.embed W.point).1 ∈ frontier L.carrier :=
    W.point_property
  exact Set.disjoint_left.mp (disjoint_frontiers K L hKL)
    hrootIncoming hrootOutgoing

/-- Every intrinsic point lying over the incoming stage frontier survives all triangle
collapses. -/
theorem incomingPoint_mem_terminalStage
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let R := componentTriangulation K L hKL q
    let C := componentCollapseData K L hKL hKFull q
    ∀ x : R.triangulation.toIntrinsic.realization,
      (R.triangulation.embed x).1 ∈ frontier K.carrier →
        x ∈ C.TerminalStage := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  let T := R.triangulation
  let C := componentCollapseData K L hKL hKFull q
  intro x hxIncoming
  obtain ⟨t, ht, hxt⟩ := x.2.2
  obtain ⟨b, hbt, hbcard, hbregular⟩ :=
    R.boundary_facewise_regular t ht
  have hxBoundary :
      (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint (T.embed x) :=
    (componentSurface_isBoundaryPoint_iff_frontiers K L hKL q (T.embed x)).mpr
      (Or.inl hxIncoming)
  have hxb : x ∈ T.toIntrinsic.faceCarrier b :=
    (hbregular x hxt).mp hxBoundary
  by_cases hbTwo : b.card = 2
  · have hbEdges : b ∈ T.toIntrinsic.edges := by
      rw [Moise.IntrinsicTwoComplex.edges, Finset.mem_biUnion]
      exact ⟨t, ht, Finset.mem_powersetCard.mpr ⟨hbt, hbTwo⟩⟩
    have hbIncidence :
        (T.faces.filter fun u => b ⊆ u).card = 1 :=
      incident_faces_card_eq_one_of_boundary_face T R.edge_valence_le_two
        ht hbt hbTwo hbregular
    have hbNeRoot : b ≠ C.rootEdge :=
      incomingBoundaryEdge_ne_rootEdge K L hKL hKFull q
        t ht b hbt hbTwo hbregular x hxb hxIncoming
    have hbNotRemoved : b ∉ C.removedEdges C.terminalIndex := by
      intro hbRemoved
      rw [RootedCollapseData.removedEdges, Finset.mem_image] at hbRemoved
      obtain ⟨f, _hf, hfb⟩ := hbRemoved
      have hbNePaired : b ≠ C.pairedEdge f := by
        intro hbPair
        by_cases hfr : f = C.root
        · subst f
          apply hbNeRoot
          simpa [RootedCollapseData.pairedEdge] using hbPair
        · have htwo :
              (T.faces.filter fun u => C.pairedEdge f ⊆ u).card = 2 := by
            simpa [RootedCollapseData.pairedEdge, hfr] using
              parentEdge_incidence_eq_two C.dual_connected C.edge_valence
                C.root f hfr
          rw [← hbPair] at htwo
          have hbad : (1 : ℕ) = 2 := hbIncidence.symm.trans htwo
          omega
      exact hbNePaired hfb.symm
    let eb : C.ActiveEdge C.terminalIndex := ⟨b, hbEdges, hbNotRemoved⟩
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨eb, hxb⟩))
  · have hbOne : b.card ≤ 1 := by omega
    obtain ⟨v, hxv⟩ :=
      T.toIntrinsic.exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
        ⟨t, ht⟩ hbt hbOne hxb
    rw [hxv]
    exact Or.inr (Set.mem_iUnion.mpr
      ⟨v, (T.toIntrinsic.vertexPoint_mem_faceCarrier_iff v {v.1}).mpr (by simp)⟩)

/-- A fixed target point used for graph cells which do not lie on the incoming boundary. -/
noncomputable def innerRetractionBasepoint : K.carrier :=
  ⟨Classical.choose K.isConnected_carrier.nonempty,
    Classical.choose_spec K.isConnected_carrier.nonempty⟩

/-- Ambient position of a retained terminal vertex. -/
noncomputable def componentTerminalVertexAmbient
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    C.TerminalVertex → X := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  let C := componentCollapseData K L hKL hKFull q
  exact fun v =>
    (R.triangulation.embed
      (C.toIntrinsic.vertexPoint (C.terminalVertexIntrinsic v))).1

/-- Retained vertices already in the inner stage stay where they are; all other vertices are
sent to one fixed inner point. -/
noncomputable def componentTerminalVertexMapToInner
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    C.TerminalVertex → K.carrier := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let C := componentCollapseData K L hKL hKFull q
  classical
  intro v
  let p := componentTerminalVertexAmbient K L hKL hKFull q v
  exact if hp : p ∈ K.carrier then ⟨p, hp⟩ else innerRetractionBasepoint K

/-- The retained-vertex map is the ambient inclusion whenever the retained vertex already lies
in the inner stage. -/
theorem componentTerminalVertexMapToInner_of_mem
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L)
    (v : let S := componentSurface K L hKL q
      let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
        S.chartedSpaceCarrierC1
      let C := componentCollapseData K L hKL hKFull q
      C.TerminalVertex)
    (hv : componentTerminalVertexAmbient K L hKL hKFull q v ∈ K.carrier) :
    componentTerminalVertexMapToInner K L hKL hKFull q v =
      ⟨componentTerminalVertexAmbient K L hKL hKFull q v, hv⟩ := by
  simp [componentTerminalVertexMapToInner, hv]

/-- A retained terminal edge is geometrically contained in the preceding compact stage. -/
def componentTerminalEdgeContainedInInner
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    Quiver.Total C.TerminalVertex → Prop := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  let C := componentCollapseData K L hKL hKFull q
  exact fun e => ∀ r : Set.Icc (0 : ℝ) 1,
    (R.triangulation.embed
      (C.toIntrinsic.edgePath
        (C.terminalEdgeIntrinsic (C.terminalTotalEdgeEquiv e)) r)).1 ∈ K.carrier

/-- Path assigned to one retained edge when mapping the terminal graph into the inner stage. -/
noncomputable def componentTerminalEdgePathToInner
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    ∀ e : Quiver.Total C.TerminalVertex,
      Path (componentTerminalVertexMapToInner K L hKL hKFull q e.left)
        (componentTerminalVertexMapToInner K L hKL hKFull q e.right) := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  let T := R.triangulation
  let C := componentCollapseData K L hKL hKFull q
  let _ : ConnectedSpace K.carrier :=
    Subtype.connectedSpace K.isConnected_carrier
  let _ : ChartedSpace (EuclideanHalfSpace 2) K.carrier :=
    K.chartedSpaceCarrierC1
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace 2) 1 K.carrier :=
    K.isManifold_one_carrierC1
  let _ : LocallyPathConnectedSpace K.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) K.carrier
  let _ : PathConnectedSpace K.carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  classical
  intro e
  by_cases he : componentTerminalEdgeContainedInInner K L hKL hKFull q e
  · let d := C.terminalEdgeIntrinsic (C.terminalTotalEdgeEquiv e)
    have hedgeZero : C.toIntrinsic.edgePath d (0 : Set.Icc (0 : ℝ) 1) =
        C.toIntrinsic.vertexPoint (C.terminalVertexIntrinsic e.left) := by
      calc
        C.toIntrinsic.edgePath d 0 = C.toIntrinsic.edgeFirstPoint d := by
          simpa using C.toIntrinsic.edgePath_zero d
        _ = C.toIntrinsic.vertexPoint (C.toIntrinsic.edgeFirstUsed d) :=
          (C.toIntrinsic.vertexPoint_edgeFirstUsed d).symm
        _ = C.toIntrinsic.vertexPoint (C.terminalVertexIntrinsic e.left) :=
          congrArg C.toIntrinsic.vertexPoint (C.terminalTotal_left_intrinsic e).symm
    have hedgeOne : C.toIntrinsic.edgePath d (1 : Set.Icc (0 : ℝ) 1) =
        C.toIntrinsic.vertexPoint (C.terminalVertexIntrinsic e.right) := by
      calc
        C.toIntrinsic.edgePath d 1 = C.toIntrinsic.edgeSecondPoint d := by
          simpa using C.toIntrinsic.edgePath_one d
        _ = C.toIntrinsic.vertexPoint (C.toIntrinsic.edgeSecondUsed d) :=
          (C.toIntrinsic.vertexPoint_edgeSecondUsed d).symm
        _ = C.toIntrinsic.vertexPoint (C.terminalVertexIntrinsic e.right) :=
          congrArg C.toIntrinsic.vertexPoint (C.terminalTotal_right_intrinsic e).symm
    let p : Set.Icc (0 : ℝ) 1 → K.carrier := fun r =>
      ⟨(T.embed (C.toIntrinsic.edgePath d r)).1, he r⟩
    have hpContinuous : Continuous p := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp
        (T.isEmbedding.continuous.comp (C.toIntrinsic.continuous_edgePath d))
    have hleftMem :
        componentTerminalVertexAmbient K L hKL hKFull q e.left ∈ K.carrier := by
      have hzero := he (0 : Set.Icc (0 : ℝ) 1)
      change (T.embed (C.toIntrinsic.edgePath d 0)).1 ∈ K.carrier at hzero
      rw [hedgeZero] at hzero
      exact hzero
    have hrightMem :
        componentTerminalVertexAmbient K L hKL hKFull q e.right ∈ K.carrier := by
      have hone := he (1 : Set.Icc (0 : ℝ) 1)
      change (T.embed (C.toIntrinsic.edgePath d 1)).1 ∈ K.carrier at hone
      rw [hedgeOne] at hone
      exact hone
    have hleftMap :
        componentTerminalVertexMapToInner K L hKL hKFull q e.left =
          ⟨componentTerminalVertexAmbient K L hKL hKFull q e.left, hleftMem⟩ := by
      simp [componentTerminalVertexMapToInner, hleftMem]
    have hrightMap :
        componentTerminalVertexMapToInner K L hKL hKFull q e.right =
          ⟨componentTerminalVertexAmbient K L hKL hKFull q e.right, hrightMem⟩ := by
      simp [componentTerminalVertexMapToInner, hrightMem]
    exact {
      toFun := p
      source' := by
        rw [hleftMap]
        apply Subtype.ext
        change (T.embed (C.toIntrinsic.edgePath d 0)).1 = _
        rw [hedgeZero]
        rfl
      target' := by
        rw [hrightMap]
        apply Subtype.ext
        change (T.embed (C.toIntrinsic.edgePath d 1)).1 = _
        rw [hedgeOne]
        rfl
      continuous_toFun := hpContinuous }
  · exact PathConnectedSpace.somePath
      (componentTerminalVertexMapToInner K L hKL hKFull q e.left)
      (componentTerminalVertexMapToInner K L hKL hKFull q e.right)

/-- On a retained edge contained in the inner stage, the assigned path is exactly that edge's
ambient parametrization. -/
theorem componentTerminalEdgePathToInner_of_contained
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let R := componentTriangulation K L hKL q
    let C := componentCollapseData K L hKL hKFull q
    ∀ (e : Quiver.Total C.TerminalVertex)
      (he : componentTerminalEdgeContainedInInner K L hKL hKFull q e)
      (r : Set.Icc (0 : ℝ) 1),
      componentTerminalEdgePathToInner K L hKL hKFull q e r =
        ⟨(R.triangulation.embed
          (C.toIntrinsic.edgePath
            (C.terminalEdgeIntrinsic (C.terminalTotalEdgeEquiv e)) r)).1,
          he r⟩ := by
  dsimp only
  intro e he r
  simp [componentTerminalEdgePathToInner, he]

/-- Cellwise mapping data from a component's retained graph into the preceding stage. -/
noncomputable def componentTerminalGraphMappingToInner
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let C := componentCollapseData K L hKL hKFull q
    GraphRealizationMapping C.TerminalVertex K.carrier := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let C := componentCollapseData K L hKL hKFull q
  exact {
    vertexMap := componentTerminalVertexMapToInner K L hKL hKFull q
    edgePath := componentTerminalEdgePathToInner K L hKL hKFull q }

/-- Every incoming-frontier point has a graph representative on which the cellwise map is
literally its ambient inclusion into the inner stage. -/
theorem exists_terminalGraph_preimage_mapping_eq_of_incoming
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let S := componentSurface K L hKL q
    let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
      S.chartedSpaceCarrierC1
    let R := componentTriangulation K L hKL q
    let C := componentCollapseData K L hKL hKFull q
    let M := componentTerminalGraphMappingToInner K L hKL hKFull q
    ∀ (x : R.triangulation.toIntrinsic.realization),
      (R.triangulation.embed x).1 ∈ frontier K.carrier →
        ∃ z : graphRealization C.TerminalVertex,
          (C.terminalGraphMap z).1 = x ∧
            (M.map z).1 = (R.triangulation.embed x).1 := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  let T := R.triangulation
  let C := componentCollapseData K L hKL hKFull q
  let M := componentTerminalGraphMappingToInner K L hKL hKFull q
  intro x hxIncoming
  obtain ⟨t, ht, hxt⟩ := x.2.2
  obtain ⟨b, hbt, hbcard, hbregular⟩ :=
    R.boundary_facewise_regular t ht
  have hxBoundary :
      (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint (T.embed x) :=
    (componentSurface_isBoundaryPoint_iff_frontiers K L hKL q (T.embed x)).mpr
      (Or.inl hxIncoming)
  have hxb : x ∈ T.toIntrinsic.faceCarrier b :=
    (hbregular x hxt).mp hxBoundary
  by_cases hbTwo : b.card = 2
  · have hbEdges : b ∈ T.toIntrinsic.edges := by
      rw [Moise.IntrinsicTwoComplex.edges, Finset.mem_biUnion]
      exact ⟨t, ht, Finset.mem_powersetCard.mpr ⟨hbt, hbTwo⟩⟩
    have hbIncidence :
        (T.faces.filter fun u => b ⊆ u).card = 1 :=
      incident_faces_card_eq_one_of_boundary_face T R.edge_valence_le_two
        ht hbt hbTwo hbregular
    have hbNeRoot : b ≠ C.rootEdge :=
      incomingBoundaryEdge_ne_rootEdge K L hKL hKFull q
        t ht b hbt hbTwo hbregular x hxb hxIncoming
    have hbNotRemoved : b ∉ C.removedEdges C.terminalIndex := by
      intro hbRemoved
      rw [RootedCollapseData.removedEdges, Finset.mem_image] at hbRemoved
      obtain ⟨f, _hf, hfb⟩ := hbRemoved
      have hbNePaired : b ≠ C.pairedEdge f := by
        intro hbPair
        by_cases hfr : f = C.root
        · subst f
          apply hbNeRoot
          simpa [RootedCollapseData.pairedEdge] using hbPair
        · have htwo :
              (T.faces.filter fun u => C.pairedEdge f ⊆ u).card = 2 := by
            simpa [RootedCollapseData.pairedEdge, hfr] using
              parentEdge_incidence_eq_two C.dual_connected C.edge_valence
                C.root f hfr
          rw [← hbPair] at htwo
          have hbad : (1 : ℕ) = 2 := hbIncidence.symm.trans htwo
          omega
      exact hbNePaired hfb.symm
    let E : T.toIntrinsic.Edge := ⟨b, hbEdges⟩
    have hxbRange : x ∈ Set.range (T.toIntrinsic.edgePath E) := by
      rwa [T.toIntrinsic.range_edgePath E]
    obtain ⟨r, hr⟩ := hxbRange
    let eb : C.TerminalEdge := ⟨b, hbEdges, hbNotRemoved⟩
    let e : Quiver.Total C.TerminalVertex := C.terminalTotalEdgeEquiv.symm eb
    have heq : C.terminalTotalEdgeEquiv e = eb :=
      C.terminalTotalEdgeEquiv.apply_symm_apply eb
    have heContained :
        componentTerminalEdgeContainedInInner K L hKL hKFull q e := by
      intro s
      change (T.embed (T.toIntrinsic.edgePath E s)).1 ∈ K.carrier
      exact K.isCompact_carrier.isClosed.frontier_subset
        (boundaryEdge_lies_in_incoming K L hKL q
          t ht b hbt hbTwo hbregular x hxb hxIncoming
          (T.toIntrinsic.edgePath E s) (by
            rw [← T.toIntrinsic.range_edgePath E]
            exact ⟨s, rfl⟩))
    refine ⟨graphEdgePath e r, ?_, ?_⟩
    · change C.toIntrinsic.edgePath
          (C.terminalEdgeIntrinsic (C.terminalTotalEdgeEquiv e)) r = x
      rw [heq]
      exact hr
    · rw [M.map_edgePath]
      change (componentTerminalEdgePathToInner K L hKL hKFull q e r).1 = _
      rw [componentTerminalEdgePathToInner_of_contained K L hKL hKFull q
        e heContained r]
      change (T.embed
        (C.toIntrinsic.edgePath
          (C.terminalEdgeIntrinsic (C.terminalTotalEdgeEquiv e)) r)).1 =
            (T.embed x).1
      rw [heq]
      exact congrArg (fun z => (T.embed z).1) hr
  · have hbOne : b.card ≤ 1 := by omega
    obtain ⟨v, hxv⟩ :=
      T.toIntrinsic.exists_eq_vertexPoint_of_mem_faceCarrier_of_card_le_one
        ⟨t, ht⟩ hbt hbOne hxb
    let v' : C.TerminalVertex := C.terminalVertexOfIntrinsic v
    have hvIntrinsic : C.terminalVertexIntrinsic v' = v := rfl
    have hvAmbient :
        componentTerminalVertexAmbient K L hKL hKFull q v' =
          (T.embed x).1 := by
      change (T.embed (C.toIntrinsic.vertexPoint
        (C.terminalVertexIntrinsic v'))).1 = (T.embed x).1
      rw [hvIntrinsic, hxv]
    have hvInner :
        componentTerminalVertexAmbient K L hKL hKFull q v' ∈ K.carrier := by
      rw [hvAmbient]
      exact K.isCompact_carrier.isClosed.frontier_subset hxIncoming
    refine ⟨graphVertex v', ?_, ?_⟩
    · change C.toIntrinsic.vertexPoint (C.terminalVertexIntrinsic v') = x
      rw [hvIntrinsic]
      exact hxv.symm
    · rw [M.map_vertex]
      change (componentTerminalVertexMapToInner K L hKL hKFull q v').1 = _
      rw [componentTerminalVertexMapToInner_of_mem K L hKL hKFull q v' hvInner]
      exact hvAmbient

/-- Retraction of one connected layer component into the preceding compact stage, obtained by
the relative finite collapse followed by the cellwise graph map. -/
noncomputable def componentRetractionToInner
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    (componentSurface K L hKL q).carrier → K.carrier := by
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let C := componentCollapseData K L hKL hKFull q
  let E := componentGraphHomotopyEquiv K L hKL hKFull q
  let M := componentTerminalGraphMappingToInner K L hKL hKFull q
  exact fun p => M.map (E p)

theorem continuous_componentRetractionToInner
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L) :
    Continuous (componentRetractionToInner K L hKL hKFull q) := by
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let M := componentTerminalGraphMappingToInner K L hKL hKFull q
  exact M.continuous_map.comp
    (componentGraphHomotopyEquiv K L hKL hKFull q).continuous

/-- The component retraction fixes the entire incoming frontier pointwise in the ambient
surface. -/
theorem componentRetractionToInner_eq_of_incoming
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (q : ambientC1SurfaceLayer K L)
    (p : (componentSurface K L hKL q).carrier)
    (hp : p.1 ∈ frontier K.carrier) :
    (componentRetractionToInner K L hKL hKFull q p).1 = p.1 := by
  let S := componentSurface K L hKL q
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let R := componentTriangulation K L hKL q
  let C := componentCollapseData K L hKL hKFull q
  let E := componentGraphHomotopyEquiv K L hKL hKFull q
  let M := componentTerminalGraphMappingToInner K L hKL hKFull q
  let x : R.triangulation.toIntrinsic.realization :=
    (componentTriangulationHomeomorph K L hKL q).symm p
  have hxEmbed : R.triangulation.embed x = p := by
    exact (componentTriangulationHomeomorph K L hKL q).apply_symm_apply p
  have hxIncoming : (R.triangulation.embed x).1 ∈ frontier K.carrier := by
    rw [hxEmbed]
    exact hp
  obtain ⟨z, hzTerminal, hzMap⟩ :=
    exists_terminalGraph_preimage_mapping_eq_of_incoming K L hKL hKFull q
      x hxIncoming
  let y : C.TerminalStage :=
    ⟨x, incomingPoint_mem_terminalStage K L hKL hKFull q x hxIncoming⟩
  have hzTerminal' : C.terminalGraphMap z = y :=
    Subtype.ext hzTerminal
  have hStageZero :
      ((C.stageZeroHomeomorph.trans
        (componentTriangulationHomeomorph K L hKL q)).symm p) =
          C.stageInclusionZero C.terminalIndex y := by
    apply Subtype.ext
    rfl
  have hEz : E p = z := by
    change C.terminalGraphHomeomorph.symm
      (C.terminalHomotopyEquiv
        ((C.stageZeroHomeomorph.trans
          (componentTriangulationHomeomorph K L hKL q)).symm p)) = z
    rw [hStageZero, C.terminalHomotopyEquiv_stageInclusionZero]
    apply C.terminalGraphHomeomorph.injective
    rw [C.terminalGraphHomeomorph.apply_symm_apply]
    exact hzTerminal'.symm
  change (M.map (E p)).1 = p.1
  rw [hEz, hzMap, hxEmbed]

/-- A chosen point in each connected component of the compact layer. -/
noncomputable def layerComponentRepresentative
    (c : ConnectedComponents (ambientC1SurfaceLayer K L)) :
    ambientC1SurfaceLayer K L :=
  Classical.choose (ConnectedComponents.surjective_coe c)

omit [T2Space X] [IsManifold mℂ 1 X] in
@[simp]
theorem layerComponentRepresentative_mk
    (c : ConnectedComponents (ambientC1SurfaceLayer K L)) :
    ConnectedComponents.mk (layerComponentRepresentative K L c) = c :=
  Classical.choose_spec (ConnectedComponents.surjective_coe c)

omit [T2Space X] [IsManifold mℂ 1 X] in
/-- A layer point belongs to the ambient component carried by the chosen representative of its
connected-component class. -/
theorem mem_componentCarrier_layerComponentRepresentative
    (p : ambientC1SurfaceLayer K L) :
    p.1 ∈ componentCarrier K L
      (layerComponentRepresentative K L (ConnectedComponents.mk p)) := by
  let q := layerComponentRepresentative K L (ConnectedComponents.mk p)
  rw [componentCarrier, connectedComponentIn_eq_image q.property]
  refine ⟨p, ?_, rfl⟩
  apply ConnectedComponents.coe_eq_coe'.mp
  exact (layerComponentRepresentative_mk K L (ConnectedComponents.mk p)).symm

/-- Disjoint union of all connected compact component surfaces of one layer. -/
abbrev LayerComponentSum
    (hKL : K.carrier ⊆ interior L.carrier) :=
  Σ c : ConnectedComponents (ambientC1SurfaceLayer K L),
    (componentSurface K L hKL (layerComponentRepresentative K L c)).carrier

/-- Assemble the disjoint union of component surfaces back into the whole layer. -/
def layerComponentAssembly
    (hKL : K.carrier ⊆ interior L.carrier) :
    LayerComponentSum K L hKL → ambientC1SurfaceLayer K L
  | ⟨c, p⟩ => ⟨p.1,
      componentCarrier_subset_layer K L (layerComponentRepresentative K L c) p.2⟩

theorem continuous_layerComponentAssembly
    (hKL : K.carrier ⊆ interior L.carrier) :
    Continuous (layerComponentAssembly K L hKL) := by
  apply continuous_sigma
  intro c
  apply Continuous.subtype_mk
  exact continuous_subtype_val

/-- The assembled point has exactly the component label indexing its summand. -/
theorem layerComponentAssembly_mk
    (hKL : K.carrier ⊆ interior L.carrier)
    (z : LayerComponentSum K L hKL) :
    ConnectedComponents.mk (layerComponentAssembly K L hKL z) = z.1 := by
  rcases z with ⟨c, p⟩
  change ConnectedComponents.mk
      (⟨p.1, componentCarrier_subset_layer K L
        (layerComponentRepresentative K L c) p.2⟩ :
          ambientC1SurfaceLayer K L) = c
  calc
    ConnectedComponents.mk
        (⟨p.1, componentCarrier_subset_layer K L
          (layerComponentRepresentative K L c) p.2⟩ :
            ambientC1SurfaceLayer K L) =
        ConnectedComponents.mk (layerComponentRepresentative K L c) := by
      apply ConnectedComponents.coe_eq_coe'.mpr
      have hpComponent := p.2
      change p.1 ∈ connectedComponentIn (ambientC1SurfaceLayer K L)
        (layerComponentRepresentative K L c) at hpComponent
      rw [connectedComponentIn_eq_image
        (layerComponentRepresentative K L c).property] at hpComponent
      obtain ⟨y, hyComponent, hy⟩ := hpComponent
      have hpoint :
          (⟨p.1, componentCarrier_subset_layer K L
            (layerComponentRepresentative K L c) p.2⟩ :
              ambientC1SurfaceLayer K L) = y :=
        Subtype.ext hy.symm
      rw [hpoint]
      exact hyComponent
    _ = c := layerComponentRepresentative_mk K L c

theorem layerComponentAssembly_surjective
    (hKL : K.carrier ⊆ interior L.carrier) :
    Function.Surjective (layerComponentAssembly K L hKL) := by
  intro p
  let z : LayerComponentSum K L hKL :=
    ⟨ConnectedComponents.mk p,
      ⟨p.1, mem_componentCarrier_layerComponentRepresentative K L p⟩⟩
  exact ⟨z, Subtype.ext rfl⟩

theorem layerComponentAssembly_injective
    (hKL : K.carrier ⊆ interior L.carrier) :
    Function.Injective (layerComponentAssembly K L hKL) := by
  intro z w hzw
  have hindex : z.1 = w.1 := by
    rw [← layerComponentAssembly_mk K L hKL z,
      ← layerComponentAssembly_mk K L hKL w, hzw]
  rcases z with ⟨c, p⟩
  rcases w with ⟨d, r⟩
  dsimp only at hindex
  subst d
  have hpr : p = r := by
    apply Subtype.ext
    exact congrArg (fun z : ambientC1SurfaceLayer K L => z.1) hzw
  subst r
  rfl

/-- The canonical disjoint-union decomposition of a compact locally connected layer. -/
noncomputable def layerComponentAssemblyHomeomorph
    (hKL : K.carrier ⊆ interior L.carrier) :
    LayerComponentSum K L hKL ≃ₜ ambientC1SurfaceLayer K L := by
  let _ : ChartedSpace (EuclideanHalfSpace 2) (ambientC1SurfaceLayer K L) :=
    chartedSpaceLayerC1 K L hKL
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace 2) 1
      (ambientC1SurfaceLayer K L) :=
    isManifold_one_layerC1 K L hKL
  let _ : LocallyPathConnectedSpace (ambientC1SurfaceLayer K L) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2)
      (ambientC1SurfaceLayer K L)
  let _ : LocallyConnectedSpace (ambientC1SurfaceLayer K L) := inferInstance
  let _ : CompactSpace (ambientC1SurfaceLayer K L) :=
    isCompact_iff_compactSpace.mp (isCompact K L)
  let _ : Finite (ConnectedComponents (ambientC1SurfaceLayer K L)) :=
    inferInstance
  let _ (c : ConnectedComponents (ambientC1SurfaceLayer K L)) :
      CompactSpace
        (componentSurface K L hKL (layerComponentRepresentative K L c)).carrier :=
    isCompact_iff_compactSpace.mp
      (componentSurface K L hKL
        (layerComponentRepresentative K L c)).isCompact_carrier
  exact IsHomeomorph.homeomorph (layerComponentAssembly K L hKL)
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨continuous_layerComponentAssembly K L hKL,
        layerComponentAssembly_injective K L hKL,
        layerComponentAssembly_surjective K L hKL⟩)

/-- The componentwise finite-collapse maps assembled on the disjoint union. -/
noncomputable def layerComponentSumRetraction
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier) :
    LayerComponentSum K L hKL → K.carrier
  | ⟨c, p⟩ => componentRetractionToInner K L hKL hKFull
      (layerComponentRepresentative K L c) p

theorem continuous_layerComponentSumRetraction
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier) :
    Continuous (layerComponentSumRetraction K L hKL hKFull) := by
  apply continuous_sigma
  intro c
  exact continuous_componentRetractionToInner K L hKL hKFull
    (layerComponentRepresentative K L c)

/-- Continuous retraction of the whole compact layer into its inner compact stage. -/
noncomputable def layerRetractionToInner
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier) :
    ambientC1SurfaceLayer K L → K.carrier :=
  layerComponentSumRetraction K L hKL hKFull ∘
    (layerComponentAssemblyHomeomorph K L hKL).symm

theorem continuous_layerRetractionToInner
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier) :
    Continuous (layerRetractionToInner K L hKL hKFull) :=
  (continuous_layerComponentSumRetraction K L hKL hKFull).comp
    (layerComponentAssemblyHomeomorph K L hKL).symm.continuous

/-- The assembled layer retraction fixes its entire incoming frontier. -/
theorem layerRetractionToInner_eq_of_incoming
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (p : ambientC1SurfaceLayer K L) (hp : p.1 ∈ frontier K.carrier) :
    (layerRetractionToInner K L hKL hKFull p).1 = p.1 := by
  let z := (layerComponentAssemblyHomeomorph K L hKL).symm p
  have hzAssembly : layerComponentAssembly K L hKL z = p :=
    (layerComponentAssemblyHomeomorph K L hKL).apply_symm_apply p
  have hzval : z.2.1 = p.1 :=
    congrArg (fun w : ambientC1SurfaceLayer K L => w.1) hzAssembly
  have hzIncoming : z.2.1 ∈ frontier K.carrier := by
    rw [hzval]
    exact hp
  change (componentRetractionToInner K L hKL hKFull
    (layerComponentRepresentative K L z.1) z.2).1 = p.1
  calc
    (componentRetractionToInner K L hKL hKFull
      (layerComponentRepresentative K L z.1) z.2).1 = z.2.1 :=
        componentRetractionToInner_eq_of_incoming K L hKL hKFull
          (layerComponentRepresentative K L z.1) z.2 hzIncoming
    _ = p.1 := hzval

/-- The preceding compact stage, viewed as a closed subset of the following stage. -/
def innerStagePart : Set L.carrier := {p | p.1 ∈ K.carrier}

omit [IsManifold mℂ 1 X] in
theorem isClosed_innerStagePart : IsClosed (innerStagePart K L) := by
  exact K.isCompact_carrier.isClosed.preimage continuous_subtype_val

/-- The closed layer, viewed as a subset of the following compact stage. -/
def layerStagePart : Set L.carrier :=
  {p | p.1 ∈ ambientC1SurfaceLayer K L}

omit [IsManifold mℂ 1 X] in
theorem isClosed_layerStagePart : IsClosed (layerStagePart K L) := by
  exact (isClosed K L).preimage continuous_subtype_val

omit [IsManifold mℂ 1 X] in
/-- The closure of the complement of the inner stage is contained in the closed layer. -/
theorem closure_compl_innerStagePart_subset_layerStagePart :
    closure ((innerStagePart K L)ᶜ) ⊆ layerStagePart K L := by
  apply closure_minimal
  · intro p hp
    refine ⟨p.2, ?_⟩
    intro hpInterior
    apply hp
    change p.1 ∈ K.carrier
    exact @interior_subset X _ K.carrier p.1 hpInterior
  · exact isClosed_layerStagePart K L

/-- The identity map into the inner stage, extended arbitrarily away from it. -/
noncomputable def stageInnerMap (p : L.carrier) : K.carrier := by
  classical
  exact if hp : p.1 ∈ K.carrier then ⟨p.1, hp⟩ else innerRetractionBasepoint K

omit [T2Space X] [IsManifold mℂ 1 X] in
theorem stageInnerMap_of_mem (p : L.carrier) (hp : p.1 ∈ K.carrier) :
    stageInnerMap K L p = ⟨p.1, hp⟩ := by
  classical
  rw [stageInnerMap]
  simp only [dif_pos hp]

/-- The layer retraction, extended arbitrarily away from the closed layer. -/
noncomputable def stageLayerMap
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (p : L.carrier) : K.carrier := by
  classical
  exact if hp : p.1 ∈ ambientC1SurfaceLayer K L then
      layerRetractionToInner K L hKL hKFull ⟨p.1, hp⟩
    else innerRetractionBasepoint K

theorem stageLayerMap_of_mem
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (p : L.carrier) (hp : p.1 ∈ ambientC1SurfaceLayer K L) :
    stageLayerMap K L hKL hKFull p =
      layerRetractionToInner K L hKL hKFull ⟨p.1, hp⟩ := by
  classical
  rw [stageLayerMap]
  simp only [dif_pos hp]

omit [T2Space X] [IsManifold mℂ 1 X] in
theorem continuousOn_stageInnerMap :
    ContinuousOn (stageInnerMap K L) (innerStagePart K L) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : innerStagePart K L → K.carrier := fun p => ⟨p.1.1, p.2⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  have heq : (innerStagePart K L).domRestrict (stageInnerMap K L) = f := by
    funext p
    exact stageInnerMap_of_mem K L p.1 p.2
  rw [heq]
  exact hf

theorem continuousOn_stageLayerMap
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier) :
    ContinuousOn (stageLayerMap K L hKL hKFull) (layerStagePart K L) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let j : layerStagePart K L → ambientC1SurfaceLayer K L :=
    fun p => ⟨p.1.1, p.2⟩
  have hj : Continuous j := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  have hcontinuous := (continuous_layerRetractionToInner K L hKL hKFull).comp hj
  have heq : (layerStagePart K L).domRestrict
      (stageLayerMap K L hKL hKFull) =
        layerRetractionToInner K L hKL hKFull ∘ j := by
    funext p
    exact stageLayerMap_of_mem K L hKL hKFull p.1 p.2
  rw [heq]
  exact hcontinuous

omit [IsManifold mℂ 1 X] in
/-- A point on the relative frontier of the inner stage inside the outer stage lies on the
ambient frontier of the inner carrier. -/
theorem innerStagePart_frontier_subset_ambient_frontier
    {p : L.carrier} (hp : p ∈ frontier (innerStagePart K L)) :
    p.1 ∈ frontier K.carrier := by
  have hpInnerPart : p ∈ innerStagePart K L :=
    (isClosed_innerStagePart K L).frontier_subset hp
  have hpInner : p.1 ∈ K.carrier := hpInnerPart
  have hpNotInteriorPart : p ∉ interior (innerStagePart K L) :=
    (mem_frontier_iff_notMem_interior hpInnerPart).mp hp
  have hpNotInterior : p.1 ∉ interior K.carrier := by
    intro hpInterior
    apply hpNotInteriorPart
    let U : Set L.carrier :=
      ((↑) : L.carrier → X) ⁻¹' interior K.carrier
    have hUopen : IsOpen U := isOpen_interior.preimage
      (continuous_subtype_val : Continuous ((↑) : L.carrier → X))
    have hUsub : U ⊆ innerStagePart K L := by
      intro z hz
      change z.1 ∈ K.carrier
      exact @interior_subset X _ K.carrier z.1 hz
    apply interior_maximal hUsub hUopen
    exact hpInterior
  exact (mem_frontier_iff_notMem_interior hpInner).mpr hpNotInterior

theorem stageInnerMap_eq_stageLayerMap_on_frontier
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    {p : L.carrier} (hp : p ∈ frontier (innerStagePart K L)) :
    stageInnerMap K L p = stageLayerMap K L hKL hKFull p := by
  have hpFrontier : p.1 ∈ frontier K.carrier :=
    innerStagePart_frontier_subset_ambient_frontier K L hp
  have hpK : p.1 ∈ K.carrier :=
    K.isCompact_carrier.isClosed.frontier_subset hpFrontier
  have hpNotInterior : p.1 ∉ interior K.carrier :=
    (mem_frontier_iff_notMem_interior hpK).mp hpFrontier
  have hpLayer : p.1 ∈ ambientC1SurfaceLayer K L := ⟨p.2, hpNotInterior⟩
  rw [stageInnerMap_of_mem K L p hpK,
    stageLayerMap_of_mem K L hKL hKFull p hpLayer]
  apply Subtype.ext
  exact (layerRetractionToInner_eq_of_incoming K L hKL hKFull
    ⟨p.1, hpLayer⟩ hpFrontier).symm

/-- Retraction from a compact stage to the preceding compact stage. -/
noncomputable def compactStageRetraction
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier) :
    L.carrier → K.carrier := by
  classical
  exact (innerStagePart K L).piecewise (stageInnerMap K L)
    (stageLayerMap K L hKL hKFull)

theorem continuous_compactStageRetraction
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier) :
    Continuous (compactStageRetraction K L hKL hKFull) := by
  classical
  change Continuous ((innerStagePart K L).piecewise (stageInnerMap K L)
    (stageLayerMap K L hKL hKFull))
  apply continuous_piecewise
  · intro p hp
    exact stageInnerMap_eq_stageLayerMap_on_frontier K L hKL hKFull hp
  · rw [(isClosed_innerStagePart K L).closure_eq]
    exact continuousOn_stageInnerMap K L
  · exact (continuousOn_stageLayerMap K L hKL hKFull).mono
      (closure_compl_innerStagePart_subset_layerStagePart K L)

/-- Inclusion of the inner compact stage into the following stage. -/
def compactStageInclusion
    (hKL : K.carrier ⊆ interior L.carrier) : K.carrier → L.carrier :=
  fun p => ⟨p.1, interior_subset (hKL p.2)⟩

omit [T2Space X] [IsManifold mℂ 1 X] in
theorem continuous_compactStageInclusion
    (hKL : K.carrier ⊆ interior L.carrier) :
    Continuous (compactStageInclusion K L hKL) :=
  continuous_subtype_val.subtype_mk _

/-- The compact-stage retraction is a literal left inverse to inclusion. -/
@[simp]
theorem compactStageRetraction_inclusion
    (hKL : K.carrier ⊆ interior L.carrier) (hKFull : IsFull K.carrier)
    (p : K.carrier) :
    compactStageRetraction K L hKL hKFull
      (compactStageInclusion K L hKL p) = p := by
  classical
  apply Subtype.ext
  change (((innerStagePart K L).piecewise (stageInnerMap K L)
    (stageLayerMap K L hKL hKFull))
      (compactStageInclusion K L hKL p)).1 = p.1
  rw [Set.piecewise_eq_of_mem]
  · exact congrArg Subtype.val
      (stageInnerMap_of_mem K L (compactStageInclusion K L hKL p) p.2)
  · exact p.2

end Submission.AmbientC1SurfaceLayer
