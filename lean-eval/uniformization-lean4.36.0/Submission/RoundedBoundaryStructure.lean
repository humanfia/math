import Submission.SurfaceRounding
import Submission.ConnectedInterior
import Submission.BoundaryStructure

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open ComplexCoordinateDisk

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X]

omit [ConnectedSpace X] in
theorem isCompact_frontier (K : AmbientC1CompactSurface X) :
    IsCompact (frontier K.carrier) :=
  K.isCompact_carrier.of_isClosed_subset isClosed_frontier
    K.isCompact_carrier.isClosed.frontier_subset

omit [ConnectedSpace X] in
/-- A selected genuinely C¹ ambient half-plane chart at a frontier point. -/
noncomputable def boundaryC1Chart (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) : AmbientRealC1OpenPartialHomeomorph X :=
  Classical.choose (K.exists_ambient_halfPlane_model p.2)

omit [T2Space X] [ConnectedSpace X] in
theorem mem_boundaryC1Chart_source (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) :
    p.1 ∈ (K.boundaryC1Chart p).toOpenPartialHomeomorph.source :=
  (Classical.choose_spec (K.exists_ambient_halfPlane_model p.2)).1

omit [T2Space X] [ConnectedSpace X] in
theorem boundaryC1Chart_isImage (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) :
    (K.boundaryC1Chart p).toOpenPartialHomeomorph.IsImage
      K.carrier coordinateHalfPlane :=
  (Classical.choose_spec (K.exists_ambient_halfPlane_model p.2)).2

omit [ConnectedSpace X] in
/-- The boundary real chart that retains its selected ambient C¹ half-plane chart. -/
noncomputable def boundaryRealC1Chart (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) :
    OpenPartialHomeomorph (frontier K.carrier) ℝ := by
  let e := K.boundaryC1Chart p
  have hpE : p.1 ∈ e.toOpenPartialHomeomorph.source :=
    K.mem_boundaryC1Chart_source p
  have hfrontierImage : e.toOpenPartialHomeomorph.IsImage
      (frontier K.carrier) coordinateBoundaryLine := by
    simpa only [frontier_coordinateHalfPlane] using
      (K.boundaryC1Chart_isImage p).frontier
  exact (subtypeLocalChartOfIsImage e.toOpenPartialHomeomorph
    hfrontierImage p hpE).transHomeomorph coordinateBoundaryLineHomeomorphReal

omit [T2Space X] [ConnectedSpace X] in
theorem mem_boundaryRealC1Chart_source (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) : p ∈ (K.boundaryRealC1Chart p).source := by
  rw [boundaryRealC1Chart, OpenPartialHomeomorph.transHomeomorph_source]
  exact mem_subtypeLocalChartOfIsImage_source
    (K.boundaryC1Chart p).toOpenPartialHomeomorph
    (by simpa only [frontier_coordinateHalfPlane] using
      (K.boundaryC1Chart_isImage p).frontier)
    p (K.mem_boundaryC1Chart_source p)

omit [T2Space X] [ConnectedSpace X] in
/-- Restrict an ambient half-plane model to the frontier and identify its boundary line with
`ℝ`. -/
theorem exists_boundaryRealChart (K : AmbientC1CompactSurface X)
    (p : frontier K.carrier) :
    ∃ e : OpenPartialHomeomorph (frontier K.carrier) ℝ,
      p ∈ e.source := by
  exact ⟨K.boundaryRealC1Chart p, K.mem_boundaryRealC1Chart_source p⟩

omit [ConnectedSpace X] in
/-- The induced one-dimensional topological atlas on the rounded C¹ frontier. -/
@[instance_reducible]
noncomputable def chartedSpaceBoundaryReal (K : AmbientC1CompactSurface X) :
    ChartedSpace ℝ (frontier K.carrier) where
  atlas := Set.range K.boundaryRealC1Chart
  chartAt := K.boundaryRealC1Chart
  mem_chart_source := K.mem_boundaryRealC1Chart_source
  chart_mem_atlas := fun p => Set.mem_range_self p

omit [T2Space X] [ConnectedSpace X] in
theorem isManifold_zero_boundaryReal (K : AmbientC1CompactSurface X) :
    letI := K.chartedSpaceBoundaryReal
    IsManifold (modelWithCornersSelf ℝ ℝ) 0 (frontier K.carrier) := by
  infer_instance

omit [T2Space X] [ConnectedSpace X] in
theorem locallyPathConnectedSpace_frontier (K : AmbientC1CompactSurface X) :
    LocallyPathConnectedSpace (frontier K.carrier) := by
  let _ := K.chartedSpaceBoundaryReal
  exact ChartedSpace.locallyPathConnectedSpace ℝ (frontier K.carrier)

omit [ConnectedSpace X] in
/-- The compact rounded C¹ frontier has finitely many connected components. -/
theorem finite_connectedComponents_frontier (K : AmbientC1CompactSurface X) :
    Finite (ConnectedComponents (frontier K.carrier)) := by
  let _ : LocallyPathConnectedSpace (frontier K.carrier) :=
    K.locallyPathConnectedSpace_frontier
  let _ : LocallyConnectedSpace (frontier K.carrier) := inferInstance
  let _ : CompactSpace (frontier K.carrier) :=
    isCompact_iff_compactSpace.mp K.isCompact_frontier
  infer_instance

omit [ConnectedSpace X] in
/-- Compactness reduces the genuine ambient C¹ boundary-chart cover to a finite family. -/
theorem exists_finite_boundaryC1Chart_cover (K : AmbientC1CompactSurface X) :
    ∃ s : Finset (frontier K.carrier),
      frontier K.carrier ⊆
        ⋃ p ∈ s, (K.boundaryC1Chart p).toOpenPartialHomeomorph.source := by
  let U : frontier K.carrier → Set X :=
    fun p => (K.boundaryC1Chart p).toOpenPartialHomeomorph.source
  have hUopen : ∀ p, IsOpen (U p) :=
    fun p => (K.boundaryC1Chart p).toOpenPartialHomeomorph.open_source
  have hcover : frontier K.carrier ⊆ ⋃ p, U p := by
    intro p hp
    exact mem_iUnion.mpr
      ⟨(⟨p, hp⟩ : frontier K.carrier), K.mem_boundaryC1Chart_source _⟩
  obtain ⟨s, hs⟩ := K.isCompact_frontier.elim_finite_subcover U hUopen hcover
  exact ⟨s, hs⟩

end AmbientC1CompactSurface

/-- The ambient subset represented by a connected component of a rounded C¹ frontier. -/
noncomputable def ambientBoundaryComponent
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : Set X :=
  Quotient.liftOn' c
    (fun q : frontier K.carrier =>
      ((↑) : frontier K.carrier → X) '' connectedComponent q)
    (by
      intro a b hab
      rw [hab])

namespace AmbientBoundaryComponent

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X]
  {K : AmbientC1CompactSurface X}

omit [T2Space X] [ConnectedSpace X] in
@[simp]
theorem apply_mk (q : frontier K.carrier) :
    ambientBoundaryComponent K (ConnectedComponents.mk q) =
      ((↑) : frontier K.carrier → X) '' connectedComponent q :=
  rfl

omit [T2Space X] [ConnectedSpace X] in
theorem subset_frontier (c : ConnectedComponents (frontier K.carrier)) :
    ambientBoundaryComponent K c ⊆ frontier K.carrier := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk]
  exact image_subset_iff.mpr fun z _ => z.property

omit [T2Space X] [ConnectedSpace X] in
theorem isConnected (c : ConnectedComponents (frontier K.carrier)) :
    IsConnected (ambientBoundaryComponent K c) := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk]
  exact isConnected_connectedComponent.image _
    continuous_subtype_val.continuousOn

omit [T2Space X] [ConnectedSpace X] in
theorem nonempty (c : ConnectedComponents (frontier K.carrier)) :
    (ambientBoundaryComponent K c).Nonempty :=
  (isConnected c).nonempty

omit [ConnectedSpace X] in
theorem isCompact (c : ConnectedComponents (frontier K.carrier)) :
    IsCompact (ambientBoundaryComponent K c) := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk]
  let _ : LocallyPathConnectedSpace (frontier K.carrier) :=
    K.locallyPathConnectedSpace_frontier
  let _ : LocallyConnectedSpace (frontier K.carrier) := inferInstance
  let _ : CompactSpace (frontier K.carrier) :=
    isCompact_iff_compactSpace.mp K.isCompact_frontier
  exact (isClosed_connectedComponent (x := q)).isCompact.image
    continuous_subtype_val

end AmbientBoundaryComponent

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X]

omit [T2Space X] [ConnectedSpace X] in
/-- Ambient C¹ half-plane charts supply connected dense interior germs. -/
theorem hasLocallyConnectedInterior (K : AmbientC1CompactSurface X) :
    HasLocallyConnectedInterior K.carrier := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  intro p hpCarrier
  by_cases hpInterior : p ∈ interior K.carrier
  · exact HasLocallyConnectedInterior.at_interior hpInterior
  · have hpFrontier : p ∈ frontier K.carrier :=
      (mem_frontier_iff_notMem_interior hpCarrier).mpr hpInterior
    obtain ⟨e, hpE, himage⟩ := K.exists_ambient_halfPlane_model hpFrontier
    have hepFrontier : e.toOpenPartialHomeomorph p ∈
        frontier coordinateHalfPlane :=
      (himage.frontier.apply_mem_iff hpE).mpr hpFrontier
    have hepClosure : e.toOpenPartialHomeomorph p ∈
        closure (interior coordinateHalfPlane) := by
      rw [closure_interior_coordinateHalfPlane]
      exact isClosed_coordinateHalfPlane.frontier_subset hepFrontier
    exact exists_local_connected_inter_of_isImage
      e.toOpenPartialHomeomorph hpE hepClosure himage.interior
        convex_interior_coordinateHalfPlane

omit [T2Space X] [ConnectedSpace X] in
theorem isConnected_interior (K : AmbientC1CompactSurface X) :
    IsConnected (interior K.carrier) := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  exact isConnected_interior_of_hasLocallyConnectedInterior
    K.isConnected_carrier K.hasLocallyConnectedInterior

end AmbientC1CompactSurface

end Submission
