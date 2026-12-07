import Submission.RelativeSurfaceTriangulation

noncomputable section


/-!
# Connected compact layer components as ambient C¹ surfaces

Each connected component of a compact layer is relatively clopen.  Shrinking the already
constructed ambient half-plane charts to the corresponding ambient open set therefore gives the
component itself an `AmbientC1CompactSurface` package.  This lets the compact triangulation and
boundary-circle interfaces be applied componentwise without changing the underlying subset of
the original Riemann surface.
-/

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open ComplexCoordinateDisk
open LeanEval.Topology.ClassificationOfSurfaces

namespace AmbientC1SurfaceLayer

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X]
  (K L : AmbientC1CompactSurface X)

/-- The ambient carrier of the connected layer component containing `q`. -/
def componentCarrier (q : ambientC1SurfaceLayer K L) : Set X :=
  connectedComponentIn (ambientC1SurfaceLayer K L) q

omit [T2Space X] [IsManifold mℂ 1 X] in
theorem componentCarrier_subset_layer
    (q : ambientC1SurfaceLayer K L) :
    componentCarrier K L q ⊆ ambientC1SurfaceLayer K L :=
  connectedComponentIn_subset _ _

omit [T2Space X] [IsManifold mℂ 1 X] in
theorem componentCarrier_isConnected
    (q : ambientC1SurfaceLayer K L) :
    IsConnected (componentCarrier K L q) :=
  isConnected_connectedComponentIn_iff.mpr q.property

omit [T2Space X] [IsManifold mℂ 1 X] in
theorem componentCarrier_nonempty
    (q : ambientC1SurfaceLayer K L) :
    (componentCarrier K L q).Nonempty :=
  (componentCarrier_isConnected K L q).nonempty

/-- Relatively clopen layer components inherit ambient C¹ half-plane charts from the layer. -/
theorem exists_component_ambientC1_halfPlane_model
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) {p : X}
    (hp : p ∈ componentCarrier K L q) :
    ∃ e : AmbientRealC1OpenPartialHomeomorph X,
      p ∈ e.toOpenPartialHomeomorph.source ∧
        e.toOpenPartialHomeomorph.IsImage
          (componentCarrier K L q) coordinateHalfPlane := by
  obtain ⟨O, _F, hOopen, _hFclosed, hcomponentOpen, _hcomponentClosed⟩ :=
    exists_open_closed_component_eq K L hKL q
  have hpLayer : p ∈ ambientC1SurfaceLayer K L :=
    componentCarrier_subset_layer K L q hp
  have hpO : p ∈ O := by
    rw [componentCarrier, hcomponentOpen] at hp
    exact hp.1
  let A := halfPlaneAtlas K L hKL
  let pLayer : ambientC1SurfaceLayer K L := ⟨p, hpLayer⟩
  let e₀ := A.chart pLayer
  let e := e₀.restrOpen O hOopen
  refine ⟨e, ?_, ?_⟩
  · change p ∈
      (e₀.toOpenPartialHomeomorph.restrOpen O hOopen).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨A.mem_source pLayer, hpO⟩
  · apply isImage_restrOpen_of_local_iff
      e₀.toOpenPartialHomeomorph (A.isImage pLayer) O hOopen
    intro z hzO
    constructor
    · intro hzLayer
      rw [componentCarrier, hcomponentOpen]
      exact ⟨hzO, hzLayer⟩
    · intro hzComponent
      exact componentCarrier_subset_layer K L q hzComponent

theorem componentCarrier_closure_interior
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    closure (interior (componentCarrier K L q)) =
      componentCarrier K L q := by
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset
      (isClosed_connectedComponentIn K L hKL q)
  · intro p hp
    by_cases hpInterior : p ∈ interior (componentCarrier K L q)
    · exact subset_closure hpInterior
    · have hpFrontier : p ∈ frontier (componentCarrier K L q) :=
        (mem_frontier_iff_notMem_interior hp).mpr hpInterior
      obtain ⟨e, hpSource, himage⟩ :=
        exists_component_ambientC1_halfPlane_model K L hKL q hp
      have hepHalfPlane :
          e.toOpenPartialHomeomorph p ∈ coordinateHalfPlane :=
        (himage hpSource).mpr hp
      have hepClosure :
          e.toOpenPartialHomeomorph p ∈
            closure (interior coordinateHalfPlane) := by
        rw [closure_interior_coordinateHalfPlane]
        exact hepHalfPlane
      exact (himage.interior.closure.apply_mem_iff hpSource).mp hepClosure

omit [IsManifold mℂ 1 X] in
/-- Because a layer component is clopen relative to the closed layer, its ambient frontier is
exactly the part of the layer frontier lying in that component. -/
theorem frontier_componentCarrier
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    frontier (componentCarrier K L q) =
      componentCarrier K L q ∩ frontier (ambientC1SurfaceLayer K L) := by
  let C := componentCarrier K L q
  let A := ambientC1SurfaceLayer K L
  obtain ⟨O, _F, hOopen, _hFclosed, hCO, _hCF⟩ :=
    exists_open_closed_component_eq K L hKL q
  have hCclosed : IsClosed C := by
    exact isClosed_connectedComponentIn K L hKL q
  have hCO' : C = A ∩ O := by
    simpa only [C, A, componentCarrier, inter_comm] using hCO
  ext p
  constructor
  · intro hp
    have hpC : p ∈ C := hCclosed.frontier_subset hp
    have hpO : p ∈ O := by
      rw [hCO'] at hpC
      exact hpC.2
    have hpBoth : p ∈ frontier (A ∩ O) ∩ O := by
      rw [← hCO']
      exact ⟨hp, hpO⟩
    rw [frontier_inter_open_inter hOopen] at hpBoth
    exact ⟨hpC, hpBoth.1⟩
  · rintro ⟨hpC, hpFrontier⟩
    change p ∈ C at hpC
    have hpO : p ∈ O := by
      rw [hCO'] at hpC
      exact hpC.2
    have hpBoth : p ∈ frontier A ∩ O := ⟨hpFrontier, hpO⟩
    rw [← frontier_inter_open_inter hOopen, ← hCO'] at hpBoth
    exact hpBoth.1

/-- A connected component of a compact layer, as a compact connected ambient C¹ surface. -/
noncomputable def componentSurface
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    AmbientC1CompactSurface X where
  carrier := componentCarrier K L q
  isCompact_carrier := isCompact_connectedComponentIn K L hKL q
  isConnected_carrier := componentCarrier_isConnected K L q
  closure_interior_carrier := componentCarrier_closure_interior K L hKL q
  exists_ambient_halfPlane_model := fun hp =>
    exists_component_ambientC1_halfPlane_model K L hKL q
      ((isClosed_connectedComponentIn K L hKL q).frontier_subset hp)

@[simp]
theorem componentSurface_carrier
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    (componentSurface K L hKL q).carrier = componentCarrier K L q :=
  rfl

/-- The boundary-regular finite Radó triangulation of a connected compact layer component.
The local charted-space instances are deliberately scoped inside the definition so that the
ambient Riemann-surface atlas remains the global default. -/
noncomputable def componentTriangulation
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L) :
    let _ : ChartedSpace (EuclideanHalfSpace 2)
        (componentSurface K L hKL q).carrier :=
      (componentSurface K L hKL q).chartedSpaceCarrierC1
    BoundaryRegularTriangulation.Data
      (componentSurface K L hKL q).carrier := by
  dsimp only
  let S := componentSurface K L hKL q
  let _ : CompactSpace S.carrier :=
    isCompact_iff_compactSpace.mp S.isCompact_carrier
  let _ : ConnectedSpace S.carrier :=
    Subtype.connectedSpace S.isConnected_carrier
  let _ : ChartedSpace (EuclideanHalfSpace 2) S.carrier :=
    S.chartedSpaceCarrierC1
  let _ : IsManifold (modelWithCornersEuclideanHalfSpace 2) 1
      S.carrier := S.isManifold_one_carrierC1
  exact BoundaryRegularTriangulation.choice S.carrier

/-- The intrinsic boundary of a connected layer component is the disjoint union of its
incoming and outgoing stage-frontier pieces. -/
theorem componentSurface_isBoundaryPoint_iff_frontiers
    (hKL : K.carrier ⊆ interior L.carrier)
    (q : ambientC1SurfaceLayer K L)
    (p : (componentSurface K L hKL q).carrier) :
    let _ : ChartedSpace (EuclideanHalfSpace 2)
        (componentSurface K L hKL q).carrier :=
      (componentSurface K L hKL q).chartedSpaceCarrierC1
    (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint p ↔
      p.1 ∈ frontier K.carrier ∨ p.1 ∈ frontier L.carrier := by
  dsimp only
  let _ : ChartedSpace (EuclideanHalfSpace 2)
      (componentSurface K L hKL q).carrier :=
    (componentSurface K L hKL q).chartedSpaceCarrierC1
  have hboundary :=
    Submission.BoundaryRegularTriangulation.AmbientC1HalfPlaneAtlas.isBoundaryPoint_iff_ambient_frontier
        (componentSurface K L hKL q).halfPlaneAtlas p
  dsimp only at hboundary
  rw [hboundary]
  rw [show frontier (componentSurface K L hKL q).carrier =
      frontier (componentCarrier K L q) by rfl,
    frontier_componentCarrier K L hKL q,
    frontier_eq_union K L hKL]
  exact and_iff_right p.2

end AmbientC1SurfaceLayer

end Submission
