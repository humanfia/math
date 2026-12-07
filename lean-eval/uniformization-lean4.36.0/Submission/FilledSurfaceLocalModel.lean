import Submission.FullSurfaceExhaustion

open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set
open ComplexCoordinateDisk

namespace FilledRegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

omit [ConnectedSpace X] [IsManifold mℂ 1 X] in
/-- A complementary component of the regularized core is open in the ambient surface. -/
theorem isOpen_core_complementComponent (L : FilledRegularizedCompactSurface X)
    (c : ConnectedComponents (L.core.carrierᶜ : Set X)) :
    IsOpen (complementComponent L.core.carrier c) := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [ComplementComponent.apply_mk_eq_connectedComponentIn]
  exact L.core.isCompact_carrier.isClosed.isOpen_compl.connectedComponentIn

/-- Filling can only remove boundary points from the finite-disk core; it creates no new
frontier. -/
theorem frontier_carrier_subset_core_frontier
    (L : FilledRegularizedCompactSurface X) :
    frontier L.carrier ⊆ frontier L.core.carrier := by
  intro p hp
  have hpCarrier : p ∈ L.carrier :=
    L.isCompact_carrier.isClosed.frontier_subset hp
  have hpCore : p ∈ L.core.carrier := by
    by_contra hpCore
    have hpCarrier' := hpCarrier
    rcases hpCarrier' with hpCore' | hpComponents
    · exact hpCore hpCore'
    · obtain ⟨c, hpcClosure⟩ := Set.mem_iUnion.mp hpComponents
      have hpc : p ∈ complementComponent L.core.carrier c.1 :=
        ComplementComponent.closure_inter_compl_subset c.1
          ⟨hpcClosure, hpCore⟩
      have hcomponentSubset :
          complementComponent L.core.carrier c.1 ⊆ L.carrier := by
        intro q hq
        exact Or.inr (Set.mem_iUnion_of_mem c (subset_closure hq))
      have hpInterior : p ∈ interior L.carrier :=
        interior_maximal hcomponentSubset
          (L.isOpen_core_complementComponent c.1) hpc
      exact (mem_frontier_iff_notMem_interior hpCarrier).mp hp hpInterior
  apply (mem_frontier_iff_notMem_interior hpCore).mpr
  intro hpCoreInterior
  exact (mem_frontier_iff_notMem_interior hpCarrier).mp hp
    (L.core_interior_subset_interior hpCoreInterior)

omit [ConnectedSpace X] in
/-- At any core frontier point, the active-circle analysis supplies either a half-plane model or
the transverse two-circle wedge model. -/
theorem core_exists_ambient_boundary_model
    (L : FilledRegularizedCompactSurface X)
    {p : X} (hp : p ∈ frontier L.core.carrier) :
    (∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧ e.IsImage L.core.carrier coordinateHalfPlane) ∨
    (∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧ e.IsImage L.core.carrier coordinateWedge) := by
  let R := L.core.regularized
  have hactive : (R.activeBoundaryIndices p).Nonempty :=
    R.activeBoundaryIndices_nonempty_of_mem_frontier hp
  have hcardPos : 0 < (R.activeBoundaryIndices p).card :=
    Finset.card_pos.mpr hactive
  have hcardLe : (R.activeBoundaryIndices p).card ≤ 2 :=
    R.card_activeBoundaryIndices_le_two p
  have hcard : (R.activeBoundaryIndices p).card = 1 ∨
      (R.activeBoundaryIndices p).card = 2 := by
    omega
  rcases hcard with hcard | hcard
  · left
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    exact R.exists_ambient_singleBoundaryChart hp hi
  · right
    obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hcard
    have hi : i ∈ R.activeBoundaryIndices p := by
      rw [hpair]
      simp
    have hj : j ∈ R.activeBoundaryIndices p := by
      rw [hpair]
      simp
    exact R.exists_ambient_doubleBoundaryChart L.core.center_eq hp hi hj hij

/-- Restrict a core boundary model to a neighborhood on which the filled carrier and core agree. -/
theorem exists_filled_ambient_model_of_core_model
    (L : FilledRegularizedCompactSurface X)
    {p : X} (hpFilled : p ∈ frontier L.carrier)
    {H : Set (ℝ × ℝ)} (hconvex : Convex ℝ Hᶜ)
    (e : OpenPartialHomeomorph X (ℝ × ℝ))
    (hpE : p ∈ e.source) (himage : e.IsImage L.core.carrier H) :
    ∃ e' : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e'.source ∧ e'.IsImage L.carrier H := by
  have hpCore : p ∈ frontier L.core.carrier :=
    L.frontier_carrier_subset_core_frontier hpFilled
  obtain ⟨U, hUopen, hpU, _hUsource, hUoutsideConnected⟩ :=
    exists_local_connected_exterior_of_isImage
      e hpE hpCore himage hconvex
  obtain ⟨q, hqU, hqCore⟩ := hUoutsideConnected.nonempty
  let c : ConnectedComponents (L.core.carrierᶜ : Set X) :=
    ConnectedComponents.mk ⟨q, hqCore⟩
  have hUoutsideSubset : U \ L.core.carrier ⊆
      complementComponent L.core.carrier c := by
    rw [ComplementComponent.apply_mk_eq_connectedComponentIn]
    exact hUoutsideConnected.isPreconnected.subset_connectedComponentIn
      ⟨hqU, hqCore⟩ (fun z hz => hz.2)
  have hcNoncompact :
      ¬ IsCompact (closure (complementComponent L.core.carrier c)) := by
    intro hc
    let d : CompactComplementComponent L.core.carrier := ⟨c, hc⟩
    have hUsubsetFilled : U ⊆ L.carrier := by
      intro z hz
      by_cases hzCore : z ∈ L.core.carrier
      · exact L.core_subset hzCore
      · exact Or.inr (Set.mem_iUnion_of_mem d
          (subset_closure (hUoutsideSubset ⟨hz, hzCore⟩)))
    have hpInterior : p ∈ interior L.carrier :=
      interior_maximal hUsubsetFilled hUopen hpU
    have hpCarrier : p ∈ L.carrier :=
      L.isCompact_carrier.isClosed.frontier_subset hpFilled
    exact (mem_frontier_iff_notMem_interior hpCarrier).mp hpFilled hpInterior
  have hUoutsideFilled : U \ L.core.carrier ⊆ L.carrierᶜ :=
    hUoutsideSubset.trans
      (FilledCarrier.complementComponent_subset_compl_of_not_compact hcNoncompact)
  have hlocalIff : ∀ z ∈ U,
      z ∈ L.core.carrier ↔ z ∈ L.carrier := by
    intro z hz
    constructor
    · intro hzCore
      exact L.core_subset hzCore
    · intro hzFilled
      by_contra hzCore
      exact hUoutsideFilled ⟨hz, hzCore⟩ hzFilled
  let e' := e.restrOpen U hUopen
  have himage' : e'.IsImage L.carrier H := by
    apply isImage_restrOpen_of_local_iff e himage U hUopen
    exact hlocalIff
  have hpE' : p ∈ e'.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpE, hpU⟩
  exact ⟨e', hpE', himage'⟩

/-- Every surviving filled frontier point has an ambient half-plane or wedge model. -/
theorem exists_ambient_boundary_model
    (L : FilledRegularizedCompactSurface X)
    {p : X} (hp : p ∈ frontier L.carrier) :
    (∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧ e.IsImage L.carrier coordinateHalfPlane) ∨
    (∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧ e.IsImage L.carrier coordinateWedge) := by
  rcases L.core_exists_ambient_boundary_model
      (L.frontier_carrier_subset_core_frontier hp) with hhalf | hwedge
  · left
    obtain ⟨e, hpE, himage⟩ := hhalf
    exact L.exists_filled_ambient_model_of_core_model hp
      convex_compl_coordinateHalfPlane e hpE himage
  · right
    obtain ⟨e, hpE, himage⟩ := hwedge
    exact L.exists_filled_ambient_model_of_core_model hp
      convex_compl_coordinateWedge e hpE himage

omit [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X]
  [IsManifold mℂ 1 X] in
/-- Postcomposing a wedge chart with the global piecewise-linear straightener gives an ambient
half-plane chart with the same source. -/
theorem straighten_wedge_isImage
    {K : Set X} (e : OpenPartialHomeomorph X (ℝ × ℝ))
    (himage : e.IsImage K coordinateWedge) :
    (e.transHomeomorph coordinateWedgeStraightening).IsImage
      K coordinateHalfPlane := by
  intro p hp
  rw [OpenPartialHomeomorph.transHomeomorph_source] at hp
  change coordinateWedgeStraightening (e p) ∈ coordinateHalfPlane ↔ p ∈ K
  rw [show coordinateWedgeStraightening (e p) ∈ coordinateHalfPlane ↔
      e p ∈ coordinateWedge by
    simp only [coordinateWedgeStraightening_apply, coordinateHalfPlane,
      coordinateWedge, Set.mem_ofPred_eq, neg_nonneg, min_le_iff]]
  exact himage hp

/-- Every filled frontier point admits one uniform ambient half-plane model. -/
theorem exists_ambient_halfPlane_model
    (L : FilledRegularizedCompactSurface X)
    {p : X} (hp : p ∈ frontier L.carrier) :
    ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧ e.IsImage L.carrier coordinateHalfPlane := by
  rcases L.exists_ambient_boundary_model hp with hhalf | hwedge
  · exact hhalf
  · obtain ⟨e, hpE, himage⟩ := hwedge
    let e' := e.transHomeomorph coordinateWedgeStraightening
    refine ⟨e', ?_, straighten_wedge_isImage e himage⟩
    change p ∈ (e.transHomeomorph coordinateWedgeStraightening).source
    rw [OpenPartialHomeomorph.transHomeomorph_source]
    exact hpE

/-- A local half-space chart on the filled carrier. -/
theorem exists_halfSpaceChart (L : FilledRegularizedCompactSurface X)
    (p : L.carrier) :
    ∃ e : OpenPartialHomeomorph L.carrier (EuclideanHalfSpace 2),
      p ∈ e.source := by
  by_cases hpInterior : p.1 ∈ interior L.carrier
  · exact ⟨interiorHalfSpaceChart L.carrier p hpInterior,
      mem_interiorHalfSpaceChart_source L.carrier p hpInterior⟩
  · have hpFrontier : p.1 ∈ frontier L.carrier :=
      (mem_frontier_iff_notMem_interior p.2).mpr hpInterior
    rcases L.exists_ambient_boundary_model hpFrontier with hhalf | hwedge
    · obtain ⟨e, hpE, himage⟩ := hhalf
      exact ⟨halfPlaneSubtypeLocalChart e himage p hpE,
        mem_halfPlaneSubtypeLocalChart_source e himage p hpE⟩
    · obtain ⟨e, hpE, himage⟩ := hwedge
      exact ⟨wedgeSubtypeLocalChart e himage p hpE,
        mem_wedgeSubtypeLocalChart_source e himage p hpE⟩

/-- The topological half-space atlas on a filled regularized compact surface. -/
@[instance_reducible]
noncomputable def chartedSpaceEuclideanHalfSpace
    (L : FilledRegularizedCompactSurface X) :
    ChartedSpace (EuclideanHalfSpace 2) L.carrier := by
  let chosenChart : L.carrier →
      OpenPartialHomeomorph L.carrier (EuclideanHalfSpace 2) :=
    fun p => Classical.choose (L.exists_halfSpaceChart p)
  exact
    { atlas := Set.range chosenChart
      chartAt := chosenChart
      mem_chart_source := fun p =>
        Classical.choose_spec (L.exists_halfSpaceChart p)
      chart_mem_atlas := fun p => Set.mem_range_self p }

theorem isManifold_zero_euclideanHalfSpace
    (L : FilledRegularizedCompactSurface X) :
    letI := L.chartedSpaceEuclideanHalfSpace
    IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 L.carrier := by
  infer_instance

end FilledRegularizedCompactSurface

end Submission
