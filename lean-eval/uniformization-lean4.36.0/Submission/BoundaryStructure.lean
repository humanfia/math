import Submission.SurfaceLayer

noncomputable section


open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set
open ComplexCoordinateDisk

/-- The vertical line which is the frontier of the standard product half-plane. -/
def coordinateBoundaryLine : Set (ℝ × ℝ) :=
  {q | q.1 = 0}

theorem frontier_coordinateHalfPlane :
    frontier coordinateHalfPlane = coordinateBoundaryLine := by
  rw [show coordinateHalfPlane =
      Set.Ici (0 : ℝ) ×ˢ (univ : Set ℝ) by
    ext q
    simp only [coordinateHalfPlane, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Ici, Set.mem_univ, and_true]]
  rw [frontier_prod_univ_eq, frontier_Ici]
  ext q
  simp [coordinateBoundaryLine]

/-- The standard boundary line, with its subtype topology, is a copy of `ℝ`. -/
noncomputable def coordinateBoundaryLineHomeomorphReal :
    coordinateBoundaryLine ≃ₜ ℝ where
  toFun q := q.1.2
  invFun t := ⟨(0, t), rfl⟩
  left_inv := by
    intro q
    apply Subtype.ext
    exact Prod.ext q.2.symm rfl
  right_inv := by
    intro t
    rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace FilledRegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

variable (L : FilledRegularizedCompactSurface X)

theorem isCompact_frontier : IsCompact (frontier L.carrier) :=
  L.isCompact_carrier.of_isClosed_subset isClosed_frontier
    (L.isCompact_carrier.isClosed.frontier_subset)

/-- Every frontier point has a chart on the frontier itself with target `ℝ`. -/
theorem exists_boundaryRealChart (p : frontier L.carrier) :
    ∃ e : OpenPartialHomeomorph (frontier L.carrier) ℝ,
      p ∈ e.source := by
  obtain ⟨e, hpE, himage⟩ := L.exists_ambient_halfPlane_model p.2
  have hfrontierImage :
      e.IsImage (frontier L.carrier) coordinateBoundaryLine := by
    simpa only [frontier_coordinateHalfPlane] using himage.frontier
  let er := subtypeLocalChartOfIsImage e hfrontierImage p hpE
  refine ⟨er.transHomeomorph coordinateBoundaryLineHomeomorphReal, ?_⟩
  rw [OpenPartialHomeomorph.transHomeomorph_source]
  exact mem_subtypeLocalChartOfIsImage_source e hfrontierImage p hpE

/-- The one-dimensional topological atlas induced on the frontier. -/
@[instance_reducible]
noncomputable def chartedSpaceBoundaryReal :
    ChartedSpace ℝ (frontier L.carrier) := by
  let chosenChart : frontier L.carrier →
      OpenPartialHomeomorph (frontier L.carrier) ℝ :=
    fun p => Classical.choose (L.exists_boundaryRealChart p)
  exact
    { atlas := Set.range chosenChart
      chartAt := chosenChart
      mem_chart_source := fun p =>
        Classical.choose_spec (L.exists_boundaryRealChart p)
      chart_mem_atlas := fun p => Set.mem_range_self p }

/-- The induced frontier atlas makes the entire boundary a topological one-manifold without
boundary.  This records the manifold conclusion separately from the local-chart constructor so
that later finite-topology arguments do not have to unfold the chosen atlas. -/
theorem isManifold_zero_boundaryReal :
    letI := L.chartedSpaceBoundaryReal
    IsManifold (modelWithCornersSelf ℝ ℝ) 0 (frontier L.carrier) := by
  infer_instance

/-- The frontier is locally path-connected in its subtype topology. -/
theorem locallyPathConnectedSpace_frontier :
    LocallyPathConnectedSpace (frontier L.carrier) := by
  let _ := L.chartedSpaceBoundaryReal
  exact ChartedSpace.locallyPathConnectedSpace ℝ (frontier L.carrier)

/-- A compact surface has only finitely many frontier components. -/
theorem finite_connectedComponents_frontier :
    Finite (ConnectedComponents (frontier L.carrier)) := by
  let _ : LocallyPathConnectedSpace (frontier L.carrier) :=
    L.locallyPathConnectedSpace_frontier
  let _ : LocallyConnectedSpace (frontier L.carrier) := inferInstance
  let _ : CompactSpace (frontier L.carrier) :=
    isCompact_iff_compactSpace.mp L.isCompact_frontier
  infer_instance

/-- A selected ambient half-plane chart centered at a frontier point.  Its two coordinate sides
separate the local inward and outward sides of the compact surface. -/
noncomputable def boundaryCollarChart (p : frontier L.carrier) :
    OpenPartialHomeomorph X (ℝ × ℝ) :=
  Classical.choose (L.exists_ambient_halfPlane_model p.2)

theorem mem_boundaryCollarChart_source (p : frontier L.carrier) :
    p.1 ∈ (L.boundaryCollarChart p).source :=
  (Classical.choose_spec (L.exists_ambient_halfPlane_model p.2)).1

theorem boundaryCollarChart_isImage (p : frontier L.carrier) :
    (L.boundaryCollarChart p).IsImage L.carrier coordinateHalfPlane :=
  (Classical.choose_spec (L.exists_ambient_halfPlane_model p.2)).2

/-- Compactness reduces the ambient boundary-collar cover to finitely many charts. -/
theorem exists_finite_boundaryCollarChart_cover :
    ∃ s : Finset (frontier L.carrier),
      frontier L.carrier ⊆
        ⋃ p ∈ s, (L.boundaryCollarChart p).source := by
  let U : frontier L.carrier → Set X :=
    fun p => (L.boundaryCollarChart p).source
  have hUopen : ∀ p, IsOpen (U p) :=
    fun p => (L.boundaryCollarChart p).open_source
  have hcover : frontier L.carrier ⊆ ⋃ p, U p := by
    intro p hp
    exact mem_iUnion.mpr
      ⟨(⟨p, hp⟩ : frontier L.carrier), L.mem_boundaryCollarChart_source _⟩
  obtain ⟨s, hs⟩ := L.isCompact_frontier.elim_finite_subcover U hUopen hcover
  exact ⟨s, hs⟩

end FilledRegularizedCompactSurface

/-- The ambient subset represented by one connected component of the frontier. -/
noncomputable def boundaryComponent
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (L : FilledRegularizedCompactSurface X)
    (c : ConnectedComponents (frontier L.carrier)) : Set X :=
  Quotient.liftOn' c
    (fun q : frontier L.carrier =>
      ((↑) : frontier L.carrier → X) '' connectedComponent q)
    (by
      intro a b hab
      rw [hab])

namespace BoundaryComponent

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
  {L : FilledRegularizedCompactSurface X}

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
@[simp]
theorem apply_mk (q : frontier L.carrier) :
    boundaryComponent L (ConnectedComponents.mk q) =
      ((↑) : frontier L.carrier → X) '' connectedComponent q :=
  rfl

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem subset_frontier (c : ConnectedComponents (frontier L.carrier)) :
    boundaryComponent L c ⊆ frontier L.carrier := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk]
  exact image_subset_iff.mpr fun z _ => z.property

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem isConnected (c : ConnectedComponents (frontier L.carrier)) :
    IsConnected (boundaryComponent L c) := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk]
  exact isConnected_connectedComponent.image _
    continuous_subtype_val.continuousOn

omit [T2Space X] [ConnectedSpace X] [IsManifold mℂ 1 X] in
theorem nonempty (c : ConnectedComponents (frontier L.carrier)) :
    (boundaryComponent L c).Nonempty :=
  (isConnected c).nonempty

theorem isCompact (c : ConnectedComponents (frontier L.carrier)) :
    IsCompact (boundaryComponent L c) := by
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [apply_mk]
  let _ : LocallyPathConnectedSpace (frontier L.carrier) :=
    L.locallyPathConnectedSpace_frontier
  let _ : LocallyConnectedSpace (frontier L.carrier) := inferInstance
  let _ : CompactSpace (frontier L.carrier) :=
    isCompact_iff_compactSpace.mp L.isCompact_frontier
  exact (isClosed_connectedComponent (x := q)).isCompact.image
    continuous_subtype_val

end BoundaryComponent

end Submission
