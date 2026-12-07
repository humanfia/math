import Submission.BoundaryLocalBicollar
import Submission.C1Reparametrization
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Topology.Subpath

set_option backward.isDefEq.respectTransparency false


open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set
open Topology

noncomputable section

/-- Data for a simple closed parametrized curve.  The half-open interval is the right
fundamental domain: requiring bijectivity there records precisely that the only identification
on the closed interval is between its two endpoints. -/
structure SimpleClosedCurve (M : Type*) [TopologicalSpace M] where
  toFun : ℝ → M
  endpoint_eq : toFun 0 = toFun 1
  continuousOn : ContinuousOn toFun (Icc 0 1)
  bijectiveOnHalfOpen : Set.BijOn toFun (Ico 0 1) univ

namespace SimpleClosedCurve

variable {M : Type*} [TopologicalSpace M]

/-- Descend a simple closed curve through the endpoint quotient. -/
noncomputable def toAddCircleMap (γ : SimpleClosedCurve M) : AddCircle (1 : ℝ) → M :=
  AddCircle.liftIco 1 0 γ.toFun

theorem toAddCircleMap_continuous (γ : SimpleClosedCurve M) :
    Continuous γ.toAddCircleMap := by
  exact AddCircle.liftIco_zero_continuous γ.endpoint_eq γ.continuousOn

theorem toAddCircleMap_bijective (γ : SimpleClosedCurve M) :
    Function.Bijective γ.toAddCircleMap := by
  constructor
  · intro x y hxy
    obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico x
    obtain ⟨b, hb, rfl⟩ := AddCircle.eq_coe_Ico y
    rw [toAddCircleMap, AddCircle.liftIco_zero_coe_apply ha,
      AddCircle.liftIco_zero_coe_apply hb] at hxy
    exact congrArg (fun t : ℝ => (t : AddCircle (1 : ℝ)))
      (γ.bijectiveOnHalfOpen.injOn ha hb hxy)
  · intro y
    have hy : y ∈ (univ : Set M) := mem_univ y
    obtain ⟨t, ht, hty⟩ := γ.bijectiveOnHalfOpen.surjOn hy
    refine ⟨(t : AddCircle (1 : ℝ)), ?_⟩
    rw [toAddCircleMap, AddCircle.liftIco_zero_coe_apply ht]
    exact hty

/-- The endpoint quotient of a simple closed curve is a homeomorphism. -/
noncomputable def toAddCircleHomeomorph [T2Space M]
    (γ : SimpleClosedCurve M) : AddCircle (1 : ℝ) ≃ₜ M :=
  (Equiv.ofBijective γ.toAddCircleMap γ.toAddCircleMap_bijective).toHomeomorphOfContinuousClosed
    γ.toAddCircleMap_continuous γ.toAddCircleMap_continuous.isClosedMap

/-- Reparametrize the endpoint quotient by mathlib's standard complex unit circle. -/
noncomputable def toCircleHomeomorph [T2Space M]
    (γ : SimpleClosedCurve M) : Circle ≃ₜ M :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.trans
    γ.toAddCircleHomeomorph

end SimpleClosedCurve

namespace AmbientC1CompactSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A fixed representative of a connected component of the frontier. -/
noncomputable def boundaryComponentRepresentative (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) : frontier K.carrier :=
  Classical.choose (ConnectedComponents.surjective_coe c)

@[simp]
theorem connectedComponents_mk_boundaryComponentRepresentative
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ConnectedComponents.mk (K.boundaryComponentRepresentative c) = c :=
  Classical.choose_spec (ConnectedComponents.surjective_coe c)

variable [T2Space X]

/-- A frontier component as an open subspace of the frontier.  This representation retains the
local real charts already constructed on the full frontier. -/
noncomputable def boundaryComponentOpens (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    TopologicalSpace.Opens (frontier K.carrier) := by
  let _ : LocallyPathConnectedSpace (frontier K.carrier) :=
    K.locallyPathConnectedSpace_frontier
  let _ : LocallyConnectedSpace (frontier K.carrier) := inferInstance
  exact ⟨connectedComponent (K.boundaryComponentRepresentative c),
    isOpen_connectedComponent⟩

/-- The intrinsic type of one selected connected frontier component. -/
abbrev BoundaryComponentType (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :=
  K.boundaryComponentOpens c

/-- Inclusion of one intrinsic boundary component into the ambient surface. -/
def boundaryComponentInclusion (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    K.BoundaryComponentType c → X :=
  fun z => z.1.1

omit [T2Space X] in
theorem range_boundaryComponentInclusion (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    range (K.boundaryComponentInclusion c) = ambientBoundaryComponent K c := by
  change range ((Subtype.val : frontier K.carrier → X) ∘
      (Subtype.val : K.BoundaryComponentType c → frontier K.carrier)) = _
  rw [Set.range_comp, Subtype.range_val]
  change ((Subtype.val : frontier K.carrier → X) ''
      connectedComponent (K.boundaryComponentRepresentative c)) = _
  conv_rhs =>
    rw [← K.connectedComponents_mk_boundaryComponentRepresentative c]
  exact AmbientBoundaryComponent.apply_mk _

instance boundaryComponentTypeNonempty (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Nonempty (K.BoundaryComponentType c) :=
  ⟨⟨K.boundaryComponentRepresentative c, mem_connectedComponent⟩⟩

instance boundaryComponentTypeConnectedSpace (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ConnectedSpace (K.BoundaryComponentType c) :=
  Subtype.connectedSpace isConnected_connectedComponent

noncomputable instance boundaryComponentTypeLocallyPathConnectedSpace
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    LocallyPathConnectedSpace (K.BoundaryComponentType c) := by
  let _ : LocallyPathConnectedSpace (frontier K.carrier) :=
    K.locallyPathConnectedSpace_frontier
  exact (K.boundaryComponentOpens c).2.locallyPathConnectedSpace

noncomputable instance boundaryComponentTypePathConnectedSpace
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    PathConnectedSpace (K.BoundaryComponentType c) :=
  PathConnectedSpace.of_locallyPathConnectedSpace

theorem isCompact_boundaryComponentOpens (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsCompact (K.boundaryComponentOpens c : Set (frontier K.carrier)) := by
  let _ : CompactSpace (frontier K.carrier) :=
    isCompact_iff_compactSpace.mp K.isCompact_frontier
  exact isClosed_connectedComponent.isCompact

noncomputable instance boundaryComponentTypeCompactSpace
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    CompactSpace (K.BoundaryComponentType c) :=
  isCompact_iff_compactSpace.mp (K.isCompact_boundaryComponentOpens c)

noncomputable instance boundaryComponentTypeChartedSpaceReal
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    ChartedSpace ℝ (K.BoundaryComponentType c) := by
  let _ : ChartedSpace ℝ (frontier K.carrier) := K.chartedSpaceBoundaryReal
  exact TopologicalSpace.Opens.instChartedSpace (K.boundaryComponentOpens c)

instance boundaryComponentTypeIsManifoldZero
    (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsManifold (modelWithCornersSelf ℝ ℝ) 0 (K.BoundaryComponentType c) := by
  infer_instance

omit [T2Space X] in
theorem boundaryComponentInclusion_isEmbedding (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    IsEmbedding (K.boundaryComponentInclusion c) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

omit [T2Space X] in
theorem boundaryComponentInclusion_continuous (K : AmbientC1CompactSurface X)
    (c : ConnectedComponents (frontier K.carrier)) :
    Continuous (K.boundaryComponentInclusion c) :=
  (K.boundaryComponentInclusion_isEmbedding c).continuous

namespace BoundaryComponentType

variable (K : AmbientC1CompactSurface X)
  (c : ConnectedComponents (frontier K.carrier))

/-- The preferred real chart of the intrinsic boundary component at a point. -/
abbrev realChartAt (z : K.BoundaryComponentType c) :
    OpenPartialHomeomorph (K.BoundaryComponentType c) ℝ :=
  chartAt ℝ z

/-- Radius of a metric ball compactly nested in the target of the preferred real chart. -/
noncomputable def arcRadius (z : K.BoundaryComponentType c) : ℝ :=
  Classical.choose (Metric.mem_nhds_iff.mp
    ((realChartAt K c z).open_target.mem_nhds
      ((realChartAt K c z).map_source (mem_chart_source ℝ z))))

omit [T2Space X] in
theorem arcRadius_pos (z : K.BoundaryComponentType c) :
    0 < arcRadius K c z :=
  (Classical.choose_spec (Metric.mem_nhds_iff.mp
    ((realChartAt K c z).open_target.mem_nhds
      ((realChartAt K c z).map_source (mem_chart_source ℝ z))))).1

omit [T2Space X] in
theorem ball_arcRadius_subset_target (z : K.BoundaryComponentType c) :
    Metric.ball ((realChartAt K c z) z) (arcRadius K c z) ⊆
      (realChartAt K c z).target :=
  (Classical.choose_spec (Metric.mem_nhds_iff.mp
    ((realChartAt K c z).open_target.mem_nhds
      ((realChartAt K c z).map_source (mem_chart_source ℝ z))))).2

/-- The smaller open coordinate arc used in the finite cover. -/
def openArc (z : K.BoundaryComponentType c) :
    Set (K.BoundaryComponentType c) :=
  (realChartAt K c z).source ∩
    realChartAt K c z ⁻¹'
      Metric.ball ((realChartAt K c z) z) (arcRadius K c z / 2)

omit [T2Space X] in
theorem isOpen_openArc (z : K.BoundaryComponentType c) :
    IsOpen (openArc K c z) :=
  (realChartAt K c z).isOpen_inter_preimage Metric.isOpen_ball

omit [T2Space X] in
theorem mem_openArc (z : K.BoundaryComponentType c) :
    z ∈ openArc K c z :=
  ⟨mem_chart_source ℝ z,
    Set.mem_preimage.mpr (Metric.mem_ball_self (half_pos (arcRadius_pos K c z)))⟩

/-- The closed coordinate arc surrounding `openArc`.  It is defined as an inverse-chart image so
its compactness and interval parametrization are immediate from the partial homeomorphism. -/
def closedArc (z : K.BoundaryComponentType c) :
    Set (K.BoundaryComponentType c) :=
  (realChartAt K c z).symm ''
    Metric.closedBall ((realChartAt K c z) z) (arcRadius K c z / 2)

omit [T2Space X] in
theorem closedBall_half_arcRadius_subset_target
    (z : K.BoundaryComponentType c) :
    Metric.closedBall ((realChartAt K c z) z) (arcRadius K c z / 2) ⊆
      (realChartAt K c z).target :=
  (Metric.closedBall_subset_ball (half_lt_self (arcRadius_pos K c z))).trans
    (ball_arcRadius_subset_target K c z)

omit [T2Space X] in
theorem openArc_subset_closedArc (z : K.BoundaryComponentType c) :
    openArc K c z ⊆ closedArc K c z := by
  intro q hq
  refine ⟨(realChartAt K c z) q, Metric.ball_subset_closedBall hq.2, ?_⟩
  exact (realChartAt K c z).left_inv hq.1

omit [T2Space X] in
theorem isCompact_closedArc (z : K.BoundaryComponentType c) :
    IsCompact (closedArc K c z) := by
  exact (isCompact_closedBall _ _).image_of_continuousOn
    ((realChartAt K c z).symm.continuousOn.mono
      (closedBall_half_arcRadius_subset_target K c z))

omit [T2Space X] in
theorem isConnected_closedArc (z : K.BoundaryComponentType c) :
    IsConnected (closedArc K c z) := by
  exact (Metric.isConnected_closedBall
      (div_nonneg (arcRadius_pos K c z).le zero_le_two)).image _
    ((realChartAt K c z).symm.continuousOn.mono
      (closedBall_half_arcRadius_subset_target K c z))

/-- Each closed coordinate arc is explicitly homeomorphic to a real closed ball. -/
noncomputable def closedBallHomeomorphClosedArc
    (z : K.BoundaryComponentType c) :
    Metric.closedBall ((realChartAt K c z) z) (arcRadius K c z / 2) ≃ₜ
      closedArc K c z :=
  (realChartAt K c z).symm.homeomorphOfImageSubsetSource
    (closedBall_half_arcRadius_subset_target K c z) rfl

/-- The left endpoint of a selected closed coordinate arc. -/
noncomputable def leftEndpoint (z : K.BoundaryComponentType c) :
    K.BoundaryComponentType c :=
  (realChartAt K c z).symm
    ((realChartAt K c z) z - arcRadius K c z / 2)

/-- The right endpoint of a selected closed coordinate arc. -/
noncomputable def rightEndpoint (z : K.BoundaryComponentType c) :
    K.BoundaryComponentType c :=
  (realChartAt K c z).symm
    ((realChartAt K c z) z + arcRadius K c z / 2)

omit [T2Space X] in
theorem leftEndpoint_coordinate_mem_closedBall
    (z : K.BoundaryComponentType c) :
    (realChartAt K c z) z - arcRadius K c z / 2 ∈
      Metric.closedBall ((realChartAt K c z) z) (arcRadius K c z / 2) := by
  rw [Real.closedBall_eq_Icc]
  exact ⟨le_rfl, by linarith [arcRadius_pos K c z]⟩

omit [T2Space X] in
theorem rightEndpoint_coordinate_mem_closedBall
    (z : K.BoundaryComponentType c) :
    (realChartAt K c z) z + arcRadius K c z / 2 ∈
      Metric.closedBall ((realChartAt K c z) z) (arcRadius K c z / 2) := by
  rw [Real.closedBall_eq_Icc]
  exact ⟨by linarith [arcRadius_pos K c z], le_rfl⟩

omit [T2Space X] in
theorem leftEndpoint_mem_chart_source (z : K.BoundaryComponentType c) :
    leftEndpoint K c z ∈ (realChartAt K c z).source := by
  exact (realChartAt K c z).mapsTo_symm
    (closedBall_half_arcRadius_subset_target K c z
      (leftEndpoint_coordinate_mem_closedBall K c z))

omit [T2Space X] in
theorem rightEndpoint_mem_chart_source (z : K.BoundaryComponentType c) :
    rightEndpoint K c z ∈ (realChartAt K c z).source := by
  exact (realChartAt K c z).mapsTo_symm
    (closedBall_half_arcRadius_subset_target K c z
      (rightEndpoint_coordinate_mem_closedBall K c z))

omit [T2Space X] in
@[simp]
theorem realChartAt_leftEndpoint (z : K.BoundaryComponentType c) :
    (realChartAt K c z) (leftEndpoint K c z) =
      (realChartAt K c z) z - arcRadius K c z / 2 := by
  exact (realChartAt K c z).right_inv
    (closedBall_half_arcRadius_subset_target K c z
      (leftEndpoint_coordinate_mem_closedBall K c z))

omit [T2Space X] in
@[simp]
theorem realChartAt_rightEndpoint (z : K.BoundaryComponentType c) :
    (realChartAt K c z) (rightEndpoint K c z) =
      (realChartAt K c z) z + arcRadius K c z / 2 := by
  exact (realChartAt K c z).right_inv
    (closedBall_half_arcRadius_subset_target K c z
      (rightEndpoint_coordinate_mem_closedBall K c z))

omit [T2Space X] in
theorem leftEndpoint_ne_rightEndpoint (z : K.BoundaryComponentType c) :
    leftEndpoint K c z ≠ rightEndpoint K c z := by
  intro h
  have := congrArg (realChartAt K c z) h
  simp only [realChartAt_leftEndpoint, realChartAt_rightEndpoint] at this
  linarith [arcRadius_pos K c z]

omit [T2Space X] in
theorem closedArc_subset_chart_source (z : K.BoundaryComponentType c) :
    closedArc K c z ⊆ (realChartAt K c z).source := by
  rintro q ⟨t, ht, rfl⟩
  exact (realChartAt K c z).mapsTo_symm
    (closedBall_half_arcRadius_subset_target K c z ht)

omit [T2Space X] in
/-- In its selected coordinate chart, a closed arc is exactly the corresponding real closed
ball. -/
theorem realChartAt_isImage_closedArc (z : K.BoundaryComponentType c) :
    (realChartAt K c z).IsImage (closedArc K c z)
      (Metric.closedBall ((realChartAt K c z) z) (arcRadius K c z / 2)) := by
  intro q hqSource
  constructor
  · intro hq
    refine ⟨(realChartAt K c z) q, hq, ?_⟩
    exact (realChartAt K c z).left_inv hqSource
  · rintro ⟨t, ht, htq⟩
    have htTarget := closedBall_half_arcRadius_subset_target K c z ht
    have hcoord : (realChartAt K c z) q = t := by
      rw [← htq]
      exact (realChartAt K c z).right_inv htTarget
    simpa only [hcoord] using ht

theorem frontier_closedArc (z : K.BoundaryComponentType c) :
    frontier (closedArc K c z) =
      {leftEndpoint K c z, rightEndpoint K c z} := by
  ext q
  constructor
  · intro hq
    have hqClosed : q ∈ closedArc K c z :=
      (isCompact_closedArc K c z).isClosed.frontier_subset hq
    have hqSource := closedArc_subset_chart_source K c z hqClosed
    have hcoord :=
      ((realChartAt_isImage_closedArc K c z).frontier.apply_mem_iff hqSource).mpr hq
    rw [frontier_closedBall _ (half_pos (arcRadius_pos K c z)).ne',
      Real.sphere_eq_pair _ (half_pos (arcRadius_pos K c z)).le] at hcoord
    rcases hcoord with hleft | hright
    · left
      exact (realChartAt K c z).injOn hqSource
        (leftEndpoint_mem_chart_source K c z) (by
          simpa only [realChartAt_leftEndpoint] using hleft)
    · right
      exact (realChartAt K c z).injOn hqSource
        (rightEndpoint_mem_chart_source K c z) (by
          simpa only [Set.mem_singleton_iff, realChartAt_rightEndpoint] using hright)
  · intro hq
    rcases hq with rfl | rfl
    · apply ((realChartAt_isImage_closedArc K c z).frontier.apply_mem_iff
        (leftEndpoint_mem_chart_source K c z)).mp
      rw [realChartAt_leftEndpoint,
        frontier_closedBall _ (half_pos (arcRadius_pos K c z)).ne',
        Real.sphere_eq_pair _ (half_pos (arcRadius_pos K c z)).le]
      exact Or.inl rfl
    · apply ((realChartAt_isImage_closedArc K c z).frontier.apply_mem_iff
        (rightEndpoint_mem_chart_source K c z)).mp
      rw [realChartAt_rightEndpoint,
        frontier_closedBall _ (half_pos (arcRadius_pos K c z)).ne',
        Real.sphere_eq_pair _ (half_pos (arcRadius_pos K c z)).le]
      exact Or.inr rfl

/-- Compactness extracts finitely many nested coordinate arcs whose open cores cover the entire
boundary component. -/
theorem exists_finite_openArc_cover :
    ∃ s : Finset (K.BoundaryComponentType c),
      (univ : Set (K.BoundaryComponentType c)) ⊆
        ⋃ z ∈ s, openArc K c z := by
  let U : K.BoundaryComponentType c → Set (K.BoundaryComponentType c) :=
    fun z => openArc K c z
  have hUopen : ∀ z, IsOpen (U z) := fun z => isOpen_openArc K c z
  have hcover : (univ : Set (K.BoundaryComponentType c)) ⊆ ⋃ z, U z := by
    intro z _hz
    exact mem_iUnion.mpr ⟨z, mem_openArc K c z⟩
  exact isCompact_univ.elim_finite_subcover U hUopen hcover

/-- A fixed finite family of coordinate arcs whose open cores cover the component. -/
noncomputable def arcCenters : Finset (K.BoundaryComponentType c) :=
  Classical.choose (exists_finite_openArc_cover K c)

theorem arcCenters_cover :
    (univ : Set (K.BoundaryComponentType c)) ⊆
      ⋃ z ∈ arcCenters K c, openArc K c z :=
  Classical.choose_spec (exists_finite_openArc_cover K c)

theorem arcCenters_nonempty : (arcCenters K c).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  let z : K.BoundaryComponentType c := Classical.choice inferInstance
  have hz := arcCenters_cover K c (show z ∈ (univ : Set _) by simp)
  simp [h] at hz

/-- The finite cut set consisting of both endpoints of every selected closed coordinate arc. -/
noncomputable def arcVertices : Finset (K.BoundaryComponentType c) := by
  classical
  exact (arcCenters K c).biUnion fun z =>
    {leftEndpoint K c z, rightEndpoint K c z}

theorem leftEndpoint_mem_arcVertices
    {z : K.BoundaryComponentType c} (hz : z ∈ arcCenters K c) :
    leftEndpoint K c z ∈ arcVertices K c := by
  classical
  exact Finset.mem_biUnion.mpr ⟨z, hz, by simp⟩

theorem rightEndpoint_mem_arcVertices
    {z : K.BoundaryComponentType c} (hz : z ∈ arcCenters K c) :
    rightEndpoint K c z ∈ arcVertices K c := by
  classical
  exact Finset.mem_biUnion.mpr ⟨z, hz, by simp⟩

theorem arcVertices_nonempty : (arcVertices K c).Nonempty := by
  obtain ⟨z, hz⟩ := arcCenters_nonempty K c
  exact ⟨leftEndpoint K c z, leftEndpoint_mem_arcVertices K c hz⟩

theorem frontier_closedArc_subset_arcVertices
    {z : K.BoundaryComponentType c} (hz : z ∈ arcCenters K c) :
    frontier (closedArc K c z) ⊆ ↑(arcVertices K c) := by
  intro q hq
  rw [frontier_closedArc K c z] at hq
  rcases hq with rfl | rfl
  · exact leftEndpoint_mem_arcVertices K c hz
  · exact rightEndpoint_mem_arcVertices K c hz

/-- The open complement of the finite endpoint set.  Its connected components are the future
open edges of the finite boundary graph. -/
noncomputable def arcVertexComplementOpens :
    TopologicalSpace.Opens (K.BoundaryComponentType c) := by
  classical
  exact ⟨(↑(arcVertices K c) : Set (K.BoundaryComponentType c))ᶜ,
    (arcVertices K c).isClosed.isOpen_compl⟩

/-- The component after removing the finite arc endpoints. -/
abbrev ArcVertexComplement := arcVertexComplementOpens K c

noncomputable instance arcVertexComplementLocallyPathConnectedSpace :
    LocallyPathConnectedSpace (ArcVertexComplement K c) :=
  (arcVertexComplementOpens K c).2.locallyPathConnectedSpace

/-- Inside the endpoint complement, every selected closed arc is clopen. -/
theorem isClopen_preimage_closedArc_arcVertexComplement
    {z : K.BoundaryComponentType c} (hz : z ∈ arcCenters K c) :
    IsClopen ((Subtype.val : ArcVertexComplement K c →
      K.BoundaryComponentType c) ⁻¹' closedArc K c z) := by
  constructor
  · exact (isCompact_closedArc K c z).isClosed.preimage continuous_subtype_val
  · rw [isOpen_induced_iff]
    refine ⟨interior (closedArc K c z), isOpen_interior, ?_⟩
    ext q
    constructor
    · intro hq
      change q.1 ∈ interior (closedArc K c z) at hq
      change q.1 ∈ closedArc K c z
      exact interior_subset hq
    · intro hqClosed
      change q.1 ∈ closedArc K c z at hqClosed
      change q.1 ∈ interior (closedArc K c z)
      have hqNotFrontier : q.1 ∉ frontier (closedArc K c z) := by
        intro hqFrontier
        exact q.2 (frontier_closedArc_subset_arcVertices K c hz hqFrontier)
      exact (mem_interior_iff_notMem_frontier hqClosed).mpr hqNotFrontier

/-- The open edges obtained after cutting at all selected arc endpoints. -/
abbrev ArcEdge := ConnectedComponents (ArcVertexComplement K c)

/-- A fixed point in an open edge. -/
noncomputable def arcEdgeRepresentative (e : ArcEdge K c) :
    ArcVertexComplement K c :=
  Classical.choose (ConnectedComponents.surjective_coe e)

@[simp]
theorem connectedComponents_mk_arcEdgeRepresentative (e : ArcEdge K c) :
    ConnectedComponents.mk (arcEdgeRepresentative K c e) = e :=
  Classical.choose_spec (ConnectedComponents.surjective_coe e)

/-- Every open-edge representative belongs to one of the selected coordinate arcs. -/
theorem exists_arcEdgeCenter (e : ArcEdge K c) :
    ∃ z ∈ arcCenters K c,
      (arcEdgeRepresentative K c e).1 ∈ openArc K c z := by
  have hcover := arcCenters_cover K c
    (show (arcEdgeRepresentative K c e).1 ∈
      (univ : Set (K.BoundaryComponentType c)) by simp)
  simpa only [mem_iUnion, exists_prop] using hcover

/-- A selected coordinate arc containing the representative of an open edge. -/
noncomputable def arcEdgeCenter (e : ArcEdge K c) :
    K.BoundaryComponentType c :=
  Classical.choose (exists_arcEdgeCenter K c e)

theorem arcEdgeCenter_mem_arcCenters (e : ArcEdge K c) :
    arcEdgeCenter K c e ∈ arcCenters K c := by
  exact (Classical.choose_spec (exists_arcEdgeCenter K c e)).1

theorem arcEdgeRepresentative_mem_openArc (e : ArcEdge K c) :
    (arcEdgeRepresentative K c e).1 ∈ openArc K c (arcEdgeCenter K c e) := by
  exact (Classical.choose_spec (exists_arcEdgeCenter K c e)).2

/-- The carrier of an open edge inside the endpoint complement. -/
def arcEdgeCarrier (e : ArcEdge K c) : Set (ArcVertexComplement K c) :=
  connectedComponent (arcEdgeRepresentative K c e)

theorem arcEdgeRepresentative_mem_carrier (e : ArcEdge K c) :
    arcEdgeRepresentative K c e ∈ arcEdgeCarrier K c e :=
  mem_connectedComponent

/-- Every cut-complement edge lies in one of the finitely selected closed coordinate arcs. -/
theorem arcEdgeCarrier_subset_selectedClosedArc (e : ArcEdge K c) :
    arcEdgeCarrier K c e ⊆
      (Subtype.val : ArcVertexComplement K c → K.BoundaryComponentType c) ⁻¹'
        closedArc K c (arcEdgeCenter K c e) := by
  apply (isClopen_preimage_closedArc_arcVertexComplement K c
    (arcEdgeCenter_mem_arcCenters K c e)).connectedComponent_subset
  exact openArc_subset_closedArc K c (arcEdgeCenter K c e)
    (arcEdgeRepresentative_mem_openArc K c e)

/-- The connected-component carrier recovers its abstract edge label. -/
theorem connectedComponents_mk_of_mem_arcEdgeCarrier
    (e : ArcEdge K c) {q : ArcVertexComplement K c}
    (hq : q ∈ arcEdgeCarrier K c e) : ConnectedComponents.mk q = e := by
  rw [← connectedComponents_mk_arcEdgeRepresentative K c e]
  exact ConnectedComponents.coe_eq_coe'.mpr hq

theorem isOpen_arcEdgeCarrier (e : ArcEdge K c) :
    IsOpen (arcEdgeCarrier K c e) := by
  let _ : LocallyPathConnectedSpace (ArcVertexComplement K c) :=
    arcVertexComplementLocallyPathConnectedSpace K c
  let _ : LocallyConnectedSpace (ArcVertexComplement K c) := inferInstance
  exact isOpen_connectedComponent

/-- An open edge viewed in the original boundary component. -/
def arcEdgeAmbientCarrier (e : ArcEdge K c) :
    Set (K.BoundaryComponentType c) :=
  (Subtype.val : ArcVertexComplement K c → K.BoundaryComponentType c) ''
    arcEdgeCarrier K c e

theorem isOpen_arcEdgeAmbientCarrier (e : ArcEdge K c) :
    IsOpen (arcEdgeAmbientCarrier K c e) := by
  exact (arcVertexComplementOpens K c).2.isOpenMap_subtype_val _
    (isOpen_arcEdgeCarrier K c e)

theorem isPreconnected_arcEdgeAmbientCarrier (e : ArcEdge K c) :
    IsPreconnected (arcEdgeAmbientCarrier K c e) := by
  exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn

theorem arcEdgeAmbientCarrier_nonempty (e : ArcEdge K c) :
    (arcEdgeAmbientCarrier K c e).Nonempty := by
  exact ⟨(arcEdgeRepresentative K c e).1,
    ⟨arcEdgeRepresentative K c e, mem_connectedComponent, rfl⟩⟩

theorem arcEdgeAmbientCarrier_subset_selectedClosedArc (e : ArcEdge K c) :
    arcEdgeAmbientCarrier K c e ⊆ closedArc K c (arcEdgeCenter K c e) := by
  rintro q ⟨q', hq', rfl⟩
  exact arcEdgeCarrier_subset_selectedClosedArc K c e hq'

theorem arcEdgeAmbientCarrier_subset_chart_source (e : ArcEdge K c) :
    arcEdgeAmbientCarrier K c e ⊆
      (realChartAt K c (arcEdgeCenter K c e)).source :=
  (arcEdgeAmbientCarrier_subset_selectedClosedArc K c e).trans
    (closedArc_subset_chart_source K c (arcEdgeCenter K c e))

/-- Coordinate image of an open edge in its selected real boundary chart. -/
def arcEdgeCoordinateSet (e : ArcEdge K c) : Set ℝ :=
  realChartAt K c (arcEdgeCenter K c e) '' arcEdgeAmbientCarrier K c e

theorem isOpen_arcEdgeCoordinateSet (e : ArcEdge K c) :
    IsOpen (arcEdgeCoordinateSet K c e) := by
  exact (realChartAt K c (arcEdgeCenter K c e)).isOpen_image_of_subset_source
    (isOpen_arcEdgeAmbientCarrier K c e)
    (arcEdgeAmbientCarrier_subset_chart_source K c e)

theorem isPreconnected_arcEdgeCoordinateSet (e : ArcEdge K c) :
    IsPreconnected (arcEdgeCoordinateSet K c e) := by
  exact (isPreconnected_arcEdgeAmbientCarrier K c e).image _
    ((realChartAt K c (arcEdgeCenter K c e)).continuousOn.mono
      (arcEdgeAmbientCarrier_subset_chart_source K c e))

theorem arcEdgeCoordinateSet_nonempty (e : ArcEdge K c) :
    (arcEdgeCoordinateSet K c e).Nonempty :=
  (arcEdgeAmbientCarrier_nonempty K c e).image _

theorem arcEdgeCoordinateSet_subset_closedBall (e : ArcEdge K c) :
    arcEdgeCoordinateSet K c e ⊆
      Metric.closedBall
        ((realChartAt K c (arcEdgeCenter K c e)) (arcEdgeCenter K c e))
        (arcRadius K c (arcEdgeCenter K c e) / 2) := by
  rintro t ⟨q, hq, rfl⟩
  exact (realChartAt_isImage_closedArc K c (arcEdgeCenter K c e)
    (arcEdgeAmbientCarrier_subset_chart_source K c e hq)).mpr
      (arcEdgeAmbientCarrier_subset_selectedClosedArc K c e hq)

theorem bddBelow_arcEdgeCoordinateSet (e : ArcEdge K c) :
    BddBelow (arcEdgeCoordinateSet K c e) := by
  refine ⟨(realChartAt K c (arcEdgeCenter K c e)) (arcEdgeCenter K c e) -
    arcRadius K c (arcEdgeCenter K c e) / 2, ?_⟩
  intro t ht
  have hball := arcEdgeCoordinateSet_subset_closedBall K c e ht
  rw [Real.closedBall_eq_Icc] at hball
  exact hball.1

theorem bddAbove_arcEdgeCoordinateSet (e : ArcEdge K c) :
    BddAbove (arcEdgeCoordinateSet K c e) := by
  refine ⟨(realChartAt K c (arcEdgeCenter K c e)) (arcEdgeCenter K c e) +
    arcRadius K c (arcEdgeCenter K c e) / 2, ?_⟩
  intro t ht
  have hball := arcEdgeCoordinateSet_subset_closedBall K c e ht
  rw [Real.closedBall_eq_Icc] at hball
  exact hball.2

/-- Left endpoint coordinate of the open interval representing an edge. -/
noncomputable def arcEdgeInf (e : ArcEdge K c) : ℝ :=
  sInf (arcEdgeCoordinateSet K c e)

/-- Right endpoint coordinate of the open interval representing an edge. -/
noncomputable def arcEdgeSup (e : ArcEdge K c) : ℝ :=
  sSup (arcEdgeCoordinateSet K c e)

theorem arcEdgeInf_lt_of_mem (e : ArcEdge K c) {t : ℝ}
    (ht : t ∈ arcEdgeCoordinateSet K c e) : arcEdgeInf K c e < t := by
  obtain ⟨ε, hε, hεsub⟩ :=
    Metric.isOpen_iff.mp (isOpen_arcEdgeCoordinateSet K c e) t ht
  let u := t - ε / 2
  have huBall : u ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [u]
    rw [show t - ε / 2 - t = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith
  have huSet := hεsub huBall
  have hinf : arcEdgeInf K c e ≤ u :=
    csInf_le (bddBelow_arcEdgeCoordinateSet K c e) huSet
  dsimp only [u] at hinf
  linarith

theorem lt_arcEdgeSup_of_mem (e : ArcEdge K c) {t : ℝ}
    (ht : t ∈ arcEdgeCoordinateSet K c e) : t < arcEdgeSup K c e := by
  obtain ⟨ε, hε, hεsub⟩ :=
    Metric.isOpen_iff.mp (isOpen_arcEdgeCoordinateSet K c e) t ht
  let u := t + ε / 2
  have huBall : u ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [u]
    rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have huSet := hεsub huBall
  have hsup : u ≤ arcEdgeSup K c e :=
    le_csSup (bddAbove_arcEdgeCoordinateSet K c e) huSet
  dsimp only [u] at hsup
  linarith

theorem arcEdgeInf_lt_arcEdgeSup (e : ArcEdge K c) :
    arcEdgeInf K c e < arcEdgeSup K c e := by
  obtain ⟨t, ht⟩ := arcEdgeCoordinateSet_nonempty K c e
  exact (arcEdgeInf_lt_of_mem K c e ht).trans (lt_arcEdgeSup_of_mem K c e ht)

/-- Every cut-complement edge is exactly one bounded open interval in a selected boundary
coordinate. -/
theorem arcEdgeCoordinateSet_eq_Ioo (e : ArcEdge K c) :
    arcEdgeCoordinateSet K c e = Ioo (arcEdgeInf K c e) (arcEdgeSup K c e) := by
  apply Subset.antisymm
  · intro t ht
    exact ⟨arcEdgeInf_lt_of_mem K c e ht, lt_arcEdgeSup_of_mem K c e ht⟩
  · exact IsConnected.Ioo_csInf_csSup_subset
      (⟨arcEdgeCoordinateSet_nonempty K c e,
        isPreconnected_arcEdgeCoordinateSet K c e⟩ :
          IsConnected (arcEdgeCoordinateSet K c e))
      (bddBelow_arcEdgeCoordinateSet K c e)
      (bddAbove_arcEdgeCoordinateSet K c e)

theorem realChartAt_isImage_arcEdgeAmbientCarrier (e : ArcEdge K c) :
    (realChartAt K c (arcEdgeCenter K c e)).IsImage
      (arcEdgeAmbientCarrier K c e) (arcEdgeCoordinateSet K c e) := by
  intro q hqSource
  constructor
  · rintro ⟨w, hw, hwq⟩
    have hwSource := arcEdgeAmbientCarrier_subset_chart_source K c e hw
    have hqw : q = w :=
      (realChartAt K c (arcEdgeCenter K c e)).injOn hqSource hwSource hwq.symm
    simpa only [hqw] using hw
  · intro hq
    exact ⟨q, hq, rfl⟩

theorem arcEdgeInf_mem_closedBall (e : ArcEdge K c) :
    arcEdgeInf K c e ∈
      Metric.closedBall
        ((realChartAt K c (arcEdgeCenter K c e)) (arcEdgeCenter K c e))
        (arcRadius K c (arcEdgeCenter K c e) / 2) := by
  apply (Metric.isClosed_closedBall : IsClosed (Metric.closedBall
    ((realChartAt K c (arcEdgeCenter K c e)) (arcEdgeCenter K c e))
    (arcRadius K c (arcEdgeCenter K c e) / 2))).closure_subset
  exact closure_mono (arcEdgeCoordinateSet_subset_closedBall K c e)
    (csInf_mem_closure (arcEdgeCoordinateSet_nonempty K c e)
      (bddBelow_arcEdgeCoordinateSet K c e))

theorem arcEdgeSup_mem_closedBall (e : ArcEdge K c) :
    arcEdgeSup K c e ∈
      Metric.closedBall
        ((realChartAt K c (arcEdgeCenter K c e)) (arcEdgeCenter K c e))
        (arcRadius K c (arcEdgeCenter K c e) / 2) := by
  apply (Metric.isClosed_closedBall : IsClosed (Metric.closedBall
    ((realChartAt K c (arcEdgeCenter K c e)) (arcEdgeCenter K c e))
    (arcRadius K c (arcEdgeCenter K c e) / 2))).closure_subset
  exact closure_mono (arcEdgeCoordinateSet_subset_closedBall K c e)
    (csSup_mem_closure (arcEdgeCoordinateSet_nonempty K c e)
      (bddAbove_arcEdgeCoordinateSet K c e))

/-- The left limit point of an open edge, transported back through its selected chart. -/
noncomputable def arcEdgeLeftEndpoint (e : ArcEdge K c) :
    K.BoundaryComponentType c :=
  (realChartAt K c (arcEdgeCenter K c e)).symm (arcEdgeInf K c e)

/-- The right limit point of an open edge, transported back through its selected chart. -/
noncomputable def arcEdgeRightEndpoint (e : ArcEdge K c) :
    K.BoundaryComponentType c :=
  (realChartAt K c (arcEdgeCenter K c e)).symm (arcEdgeSup K c e)

theorem arcEdgeLeftEndpoint_mem_chart_source (e : ArcEdge K c) :
    arcEdgeLeftEndpoint K c e ∈
      (realChartAt K c (arcEdgeCenter K c e)).source := by
  exact (realChartAt K c (arcEdgeCenter K c e)).mapsTo_symm
    (closedBall_half_arcRadius_subset_target K c (arcEdgeCenter K c e)
      (arcEdgeInf_mem_closedBall K c e))

theorem arcEdgeRightEndpoint_mem_chart_source (e : ArcEdge K c) :
    arcEdgeRightEndpoint K c e ∈
      (realChartAt K c (arcEdgeCenter K c e)).source := by
  exact (realChartAt K c (arcEdgeCenter K c e)).mapsTo_symm
    (closedBall_half_arcRadius_subset_target K c (arcEdgeCenter K c e)
      (arcEdgeSup_mem_closedBall K c e))

@[simp]
theorem realChartAt_arcEdgeLeftEndpoint (e : ArcEdge K c) :
    (realChartAt K c (arcEdgeCenter K c e)) (arcEdgeLeftEndpoint K c e) =
      arcEdgeInf K c e := by
  exact (realChartAt K c (arcEdgeCenter K c e)).right_inv
    (closedBall_half_arcRadius_subset_target K c (arcEdgeCenter K c e)
      (arcEdgeInf_mem_closedBall K c e))

@[simp]
theorem realChartAt_arcEdgeRightEndpoint (e : ArcEdge K c) :
    (realChartAt K c (arcEdgeCenter K c e)) (arcEdgeRightEndpoint K c e) =
      arcEdgeSup K c e := by
  exact (realChartAt K c (arcEdgeCenter K c e)).right_inv
    (closedBall_half_arcRadius_subset_target K c (arcEdgeCenter K c e)
      (arcEdgeSup_mem_closedBall K c e))

theorem arcEdgeLeftEndpoint_ne_rightEndpoint (e : ArcEdge K c) :
    arcEdgeLeftEndpoint K c e ≠ arcEdgeRightEndpoint K c e := by
  intro h
  have := congrArg (realChartAt K c (arcEdgeCenter K c e)) h
  simp only [realChartAt_arcEdgeLeftEndpoint,
    realChartAt_arcEdgeRightEndpoint] at this
  exact (arcEdgeInf_lt_arcEdgeSup K c e).ne this

theorem arcEdgeInf_not_mem_coordinateSet (e : ArcEdge K c) :
    arcEdgeInf K c e ∉ arcEdgeCoordinateSet K c e := by
  rw [arcEdgeCoordinateSet_eq_Ioo K c e]
  exact fun h => (lt_irrefl _ h.1)

theorem arcEdgeSup_not_mem_coordinateSet (e : ArcEdge K c) :
    arcEdgeSup K c e ∉ arcEdgeCoordinateSet K c e := by
  rw [arcEdgeCoordinateSet_eq_Ioo K c e]
  exact fun h => (lt_irrefl _ h.2)

theorem arcEdgeLeftEndpoint_not_mem_ambientCarrier (e : ArcEdge K c) :
    arcEdgeLeftEndpoint K c e ∉ arcEdgeAmbientCarrier K c e := by
  intro h
  apply arcEdgeInf_not_mem_coordinateSet K c e
  exact ⟨arcEdgeLeftEndpoint K c e, h, realChartAt_arcEdgeLeftEndpoint K c e⟩

theorem arcEdgeRightEndpoint_not_mem_ambientCarrier (e : ArcEdge K c) :
    arcEdgeRightEndpoint K c e ∉ arcEdgeAmbientCarrier K c e := by
  intro h
  apply arcEdgeSup_not_mem_coordinateSet K c e
  exact ⟨arcEdgeRightEndpoint K c e, h, realChartAt_arcEdgeRightEndpoint K c e⟩

theorem arcEdgeLeftEndpoint_mem_closure_ambientCarrier (e : ArcEdge K c) :
    arcEdgeLeftEndpoint K c e ∈ closure (arcEdgeAmbientCarrier K c e) := by
  apply (realChartAt_isImage_arcEdgeAmbientCarrier K c e).closure.apply_mem_iff
    (arcEdgeLeftEndpoint_mem_chart_source K c e) |>.mp
  rw [realChartAt_arcEdgeLeftEndpoint]
  exact csInf_mem_closure (arcEdgeCoordinateSet_nonempty K c e)
    (bddBelow_arcEdgeCoordinateSet K c e)

theorem arcEdgeRightEndpoint_mem_closure_ambientCarrier (e : ArcEdge K c) :
    arcEdgeRightEndpoint K c e ∈ closure (arcEdgeAmbientCarrier K c e) := by
  apply (realChartAt_isImage_arcEdgeAmbientCarrier K c e).closure.apply_mem_iff
    (arcEdgeRightEndpoint_mem_chart_source K c e) |>.mp
  rw [realChartAt_arcEdgeRightEndpoint]
  exact csSup_mem_closure (arcEdgeCoordinateSet_nonempty K c e)
    (bddAbove_arcEdgeCoordinateSet K c e)

theorem mem_arcVertices_of_mem_closure_arcEdgeAmbientCarrier
    (e : ArcEdge K c) {q : K.BoundaryComponentType c}
    (hq : q ∈ closure (arcEdgeAmbientCarrier K c e))
    (hqNot : q ∉ arcEdgeAmbientCarrier K c e) :
    q ∈ arcVertices K c := by
  by_contra hqVertex
  let q' : ArcVertexComplement K c := ⟨q, hqVertex⟩
  have hpre : q' ∈
      (Subtype.val : ArcVertexComplement K c → K.BoundaryComponentType c) ⁻¹'
        closure (arcEdgeAmbientCarrier K c e) := hq
  have hopenMap := (arcVertexComplementOpens K c).2.isOpenEmbedding_subtypeVal.isOpenMap
  have hpre' : q' ∈ closure ((Subtype.val : ArcVertexComplement K c →
      K.BoundaryComponentType c) ⁻¹' arcEdgeAmbientCarrier K c e) := by
    exact hopenMap.preimage_closure_subset_closure_preimage hpre
  have hpreimage :
      (Subtype.val : ArcVertexComplement K c → K.BoundaryComponentType c) ⁻¹'
          arcEdgeAmbientCarrier K c e = arcEdgeCarrier K c e := by
    exact Set.preimage_image_eq _ Subtype.val_injective
  rw [hpreimage] at hpre'
  have hmem : q' ∈ arcEdgeCarrier K c e :=
    isClosed_connectedComponent.closure_subset hpre'
  exact hqNot ⟨q', hmem, rfl⟩

theorem arcEdgeLeftEndpoint_mem_arcVertices (e : ArcEdge K c) :
    arcEdgeLeftEndpoint K c e ∈ arcVertices K c :=
  mem_arcVertices_of_mem_closure_arcEdgeAmbientCarrier K c e
    (arcEdgeLeftEndpoint_mem_closure_ambientCarrier K c e)
    (arcEdgeLeftEndpoint_not_mem_ambientCarrier K c e)

theorem arcEdgeRightEndpoint_mem_arcVertices (e : ArcEdge K c) :
    arcEdgeRightEndpoint K c e ∈ arcVertices K c :=
  mem_arcVertices_of_mem_closure_arcEdgeAmbientCarrier K c e
    (arcEdgeRightEndpoint_mem_closure_ambientCarrier K c e)
    (arcEdgeRightEndpoint_not_mem_ambientCarrier K c e)

/-- The closed edge associated to one component of the endpoint complement. -/
def arcEdgeClosedCarrier (e : ArcEdge K c) :
    Set (K.BoundaryComponentType c) :=
  closure (arcEdgeAmbientCarrier K c e)

theorem arcEdgeClosedCarrier_subset_selectedClosedArc (e : ArcEdge K c) :
    arcEdgeClosedCarrier K c e ⊆ closedArc K c (arcEdgeCenter K c e) := by
  exact closure_minimal (arcEdgeAmbientCarrier_subset_selectedClosedArc K c e)
    (isCompact_closedArc K c (arcEdgeCenter K c e)).isClosed

theorem arcEdgeClosedCarrier_subset_chart_source (e : ArcEdge K c) :
    arcEdgeClosedCarrier K c e ⊆
      (realChartAt K c (arcEdgeCenter K c e)).source :=
  (arcEdgeClosedCarrier_subset_selectedClosedArc K c e).trans
    (closedArc_subset_chart_source K c (arcEdgeCenter K c e))

/-- The selected boundary chart identifies a closed edge with the closed interval between its
two endpoint coordinates. -/
theorem realChartAt_isImage_arcEdgeClosedCarrier (e : ArcEdge K c) :
    (realChartAt K c (arcEdgeCenter K c e)).IsImage
      (arcEdgeClosedCarrier K c e) (Icc (arcEdgeInf K c e) (arcEdgeSup K c e)) := by
  have h := (realChartAt_isImage_arcEdgeAmbientCarrier K c e).closure
  rw [arcEdgeCoordinateSet_eq_Ioo K c e,
    closure_Ioo (arcEdgeInf_lt_arcEdgeSup K c e).ne] at h
  exact h

theorem arcEdgeIcc_subset_closedBall (e : ArcEdge K c) :
    Icc (arcEdgeInf K c e) (arcEdgeSup K c e) ⊆
      Metric.closedBall
        ((realChartAt K c (arcEdgeCenter K c e)) (arcEdgeCenter K c e))
        (arcRadius K c (arcEdgeCenter K c e) / 2) := by
  intro t ht
  rw [Real.closedBall_eq_Icc]
  have hinf := arcEdgeInf_mem_closedBall K c e
  have hsup := arcEdgeSup_mem_closedBall K c e
  rw [Real.closedBall_eq_Icc] at hinf hsup
  exact ⟨hinf.1.trans ht.1, ht.2.trans hsup.2⟩

theorem arcEdgeIcc_subset_chart_target (e : ArcEdge K c) :
    Icc (arcEdgeInf K c e) (arcEdgeSup K c e) ⊆
      (realChartAt K c (arcEdgeCenter K c e)).target :=
  (arcEdgeIcc_subset_closedBall K c e).trans
    (closedBall_half_arcRadius_subset_target K c (arcEdgeCenter K c e))

theorem image_chartSymm_arcEdgeIcc (e : ArcEdge K c) :
    (realChartAt K c (arcEdgeCenter K c e)).symm ''
        Icc (arcEdgeInf K c e) (arcEdgeSup K c e) =
      arcEdgeClosedCarrier K c e := by
  ext q
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htTarget := arcEdgeIcc_subset_chart_target K c e ht
    have hsource :=
      (realChartAt K c (arcEdgeCenter K c e)).mapsTo_symm htTarget
    apply (realChartAt_isImage_arcEdgeClosedCarrier K c e hsource).mp
    rw [(realChartAt K c (arcEdgeCenter K c e)).right_inv htTarget]
    exact ht
  · intro hq
    have hsource := arcEdgeClosedCarrier_subset_chart_source K c e hq
    have hcoord := (realChartAt_isImage_arcEdgeClosedCarrier K c e hsource).mpr hq
    refine ⟨(realChartAt K c (arcEdgeCenter K c e)) q, hcoord, ?_⟩
    exact (realChartAt K c (arcEdgeCenter K c e)).left_inv hsource

/-- Every closed edge is explicitly a compact interval. -/
noncomputable def arcEdgeClosedHomeomorph (e : ArcEdge K c) :
    Icc (arcEdgeInf K c e) (arcEdgeSup K c e) ≃ₜ
      arcEdgeClosedCarrier K c e :=
  (realChartAt K c (arcEdgeCenter K c e)).symm.homeomorphOfImageSubsetSource
    (arcEdgeIcc_subset_chart_target K c e) (image_chartSymm_arcEdgeIcc K c e)

@[simp]
theorem arcEdgeClosedHomeomorph_leftEndpoint (e : ArcEdge K c) :
    arcEdgeClosedHomeomorph K c e
      ⟨arcEdgeInf K c e, left_mem_Icc.mpr (arcEdgeInf_lt_arcEdgeSup K c e).le⟩ =
      ⟨arcEdgeLeftEndpoint K c e,
        arcEdgeLeftEndpoint_mem_closure_ambientCarrier K c e⟩ :=
  rfl

@[simp]
theorem arcEdgeClosedHomeomorph_rightEndpoint (e : ArcEdge K c) :
    arcEdgeClosedHomeomorph K c e
      ⟨arcEdgeSup K c e, right_mem_Icc.mpr (arcEdgeInf_lt_arcEdgeSup K c e).le⟩ =
      ⟨arcEdgeRightEndpoint K c e,
        arcEdgeRightEndpoint_mem_closure_ambientCarrier K c e⟩ :=
  rfl

/-- A closed edge consists of its open edge and exactly its two endpoint vertices. -/
theorem arcEdgeClosedCarrier_eq_open_union_endpoints (e : ArcEdge K c) :
    arcEdgeClosedCarrier K c e =
      arcEdgeAmbientCarrier K c e ∪
        {arcEdgeLeftEndpoint K c e, arcEdgeRightEndpoint K c e} := by
  apply Subset.antisymm
  · intro q hq
    have hsource := arcEdgeClosedCarrier_subset_chart_source K c e hq
    have hcoord := (realChartAt_isImage_arcEdgeClosedCarrier K c e hsource).mpr hq
    by_cases hleft :
        (realChartAt K c (arcEdgeCenter K c e)) q = arcEdgeInf K c e
    · right
      left
      exact (realChartAt K c (arcEdgeCenter K c e)).injOn hsource
        (arcEdgeLeftEndpoint_mem_chart_source K c e) (by
          simpa only [realChartAt_arcEdgeLeftEndpoint] using hleft)
    by_cases hright :
        (realChartAt K c (arcEdgeCenter K c e)) q = arcEdgeSup K c e
    · right
      right
      exact (realChartAt K c (arcEdgeCenter K c e)).injOn hsource
        (arcEdgeRightEndpoint_mem_chart_source K c e) (by
          simpa only [realChartAt_arcEdgeRightEndpoint, Set.mem_singleton_iff] using hright)
    · left
      apply (realChartAt_isImage_arcEdgeAmbientCarrier K c e hsource).mp
      rw [arcEdgeCoordinateSet_eq_Ioo K c e]
      exact ⟨lt_of_le_of_ne hcoord.1 (Ne.symm hleft),
        lt_of_le_of_ne hcoord.2 hright⟩
  · intro q hq
    rcases hq with hq | hq
    · exact subset_closure hq
    · rcases hq with rfl | rfl
      · exact arcEdgeLeftEndpoint_mem_closure_ambientCarrier K c e
      · exact arcEdgeRightEndpoint_mem_closure_ambientCarrier K c e

/-- A vertex of the finite cut set. -/
abbrev ArcVertex := {q : K.BoundaryComponentType c // q ∈ arcVertices K c}

/-- A chart neighborhood of a cut vertex avoiding every other cut vertex. -/
noncomputable def vertexIsolationNeighborhood (v : ArcVertex K c) :
    Set (K.BoundaryComponentType c) := by
  classical
  exact (realChartAt K c v.1).source ∩
    (↑((arcVertices K c).erase v.1) : Set (K.BoundaryComponentType c))ᶜ

theorem isOpen_vertexIsolationNeighborhood (v : ArcVertex K c) :
    IsOpen (vertexIsolationNeighborhood K c v) := by
  classical
  exact (realChartAt K c v.1).open_source.inter
    ((arcVertices K c).erase v.1).isClosed.isOpen_compl

theorem vertex_mem_vertexIsolationNeighborhood (v : ArcVertex K c) :
    v.1 ∈ vertexIsolationNeighborhood K c v := by
  classical
  refine ⟨mem_chart_source ℝ v.1, ?_⟩
  simp

/-- Coordinate image of the vertex-isolating chart neighborhood. -/
def vertexCoordinateNeighborhood (v : ArcVertex K c) : Set ℝ :=
  realChartAt K c v.1 '' vertexIsolationNeighborhood K c v

theorem isOpen_vertexCoordinateNeighborhood (v : ArcVertex K c) :
    IsOpen (vertexCoordinateNeighborhood K c v) := by
  exact (realChartAt K c v.1).isOpen_image_of_subset_source
    (isOpen_vertexIsolationNeighborhood K c v) inter_subset_left

theorem vertexCoordinate_mem_neighborhood (v : ArcVertex K c) :
    (realChartAt K c v.1) v.1 ∈ vertexCoordinateNeighborhood K c v :=
  ⟨v.1, vertex_mem_vertexIsolationNeighborhood K c v, rfl⟩

/-- A positive coordinate radius around a cut vertex that meets no other cut vertex. -/
noncomputable def vertexProbeRadius (v : ArcVertex K c) : ℝ :=
  Classical.choose (Metric.mem_nhds_iff.mp
    ((isOpen_vertexCoordinateNeighborhood K c v).mem_nhds
      (vertexCoordinate_mem_neighborhood K c v)))

theorem vertexProbeRadius_pos (v : ArcVertex K c) :
    0 < vertexProbeRadius K c v :=
  (Classical.choose_spec (Metric.mem_nhds_iff.mp
    ((isOpen_vertexCoordinateNeighborhood K c v).mem_nhds
      (vertexCoordinate_mem_neighborhood K c v)))).1

theorem ball_vertexProbeRadius_subset_coordinateNeighborhood
    (v : ArcVertex K c) :
    Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) ⊆
      vertexCoordinateNeighborhood K c v :=
  (Classical.choose_spec (Metric.mem_nhds_iff.mp
    ((isOpen_vertexCoordinateNeighborhood K c v).mem_nhds
      (vertexCoordinate_mem_neighborhood K c v)))).2

theorem ball_vertexProbeRadius_subset_chart_target (v : ArcVertex K c) :
    Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) ⊆
      (realChartAt K c v.1).target := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ :=
    ball_vertexProbeRadius_subset_coordinateNeighborhood K c v ht
  exact (realChartAt K c v.1).map_source hq.1

/-- A point just to the left of a cut vertex in its isolating chart. -/
noncomputable def leftVertexProbePoint (v : ArcVertex K c) :
    K.BoundaryComponentType c :=
  (realChartAt K c v.1).symm
    ((realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2)

/-- A point just to the right of a cut vertex in its isolating chart. -/
noncomputable def rightVertexProbePoint (v : ArcVertex K c) :
    K.BoundaryComponentType c :=
  (realChartAt K c v.1).symm
    ((realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2)

theorem leftVertexProbeCoordinate_mem_ball (v : ArcVertex K c) :
    (realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2 ∈
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
  rw [Metric.mem_ball, Real.dist_eq,
    show (realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2 -
      (realChartAt K c v.1) v.1 = -(vertexProbeRadius K c v / 2) by ring,
    abs_neg, abs_of_pos (half_pos (vertexProbeRadius_pos K c v))]
  linarith [vertexProbeRadius_pos K c v]

theorem rightVertexProbeCoordinate_mem_ball (v : ArcVertex K c) :
    (realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2 ∈
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
  rw [Metric.mem_ball, Real.dist_eq,
    show (realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2 -
      (realChartAt K c v.1) v.1 = vertexProbeRadius K c v / 2 by ring,
    abs_of_pos (half_pos (vertexProbeRadius_pos K c v))]
  linarith [vertexProbeRadius_pos K c v]

theorem leftVertexProbePoint_mem_isolation (v : ArcVertex K c) :
    leftVertexProbePoint K c v ∈ vertexIsolationNeighborhood K c v := by
  have ht := ball_vertexProbeRadius_subset_coordinateNeighborhood K c v
    (leftVertexProbeCoordinate_mem_ball K c v)
  obtain ⟨q, hq, hqcoord⟩ := ht
  have heq : leftVertexProbePoint K c v = q := by
    rw [leftVertexProbePoint, ← hqcoord]
    exact (realChartAt K c v.1).left_inv hq.1
  simpa only [heq] using hq

theorem rightVertexProbePoint_mem_isolation (v : ArcVertex K c) :
    rightVertexProbePoint K c v ∈ vertexIsolationNeighborhood K c v := by
  have ht := ball_vertexProbeRadius_subset_coordinateNeighborhood K c v
    (rightVertexProbeCoordinate_mem_ball K c v)
  obtain ⟨q, hq, hqcoord⟩ := ht
  have heq : rightVertexProbePoint K c v = q := by
    rw [rightVertexProbePoint, ← hqcoord]
    exact (realChartAt K c v.1).left_inv hq.1
  simpa only [heq] using hq

@[simp]
theorem realChartAt_leftVertexProbePoint (v : ArcVertex K c) :
    (realChartAt K c v.1) (leftVertexProbePoint K c v) =
      (realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2 := by
  exact (realChartAt K c v.1).right_inv
    (ball_vertexProbeRadius_subset_chart_target K c v
      (leftVertexProbeCoordinate_mem_ball K c v))

@[simp]
theorem realChartAt_rightVertexProbePoint (v : ArcVertex K c) :
    (realChartAt K c v.1) (rightVertexProbePoint K c v) =
      (realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2 := by
  exact (realChartAt K c v.1).right_inv
    (ball_vertexProbeRadius_subset_chart_target K c v
      (rightVertexProbeCoordinate_mem_ball K c v))

theorem leftVertexProbePoint_ne_vertex (v : ArcVertex K c) :
    leftVertexProbePoint K c v ≠ v.1 := by
  intro h
  have := congrArg (realChartAt K c v.1) h
  simp only [realChartAt_leftVertexProbePoint] at this
  linarith [vertexProbeRadius_pos K c v]

theorem rightVertexProbePoint_ne_vertex (v : ArcVertex K c) :
    rightVertexProbePoint K c v ≠ v.1 := by
  intro h
  have := congrArg (realChartAt K c v.1) h
  simp only [realChartAt_rightVertexProbePoint] at this
  linarith [vertexProbeRadius_pos K c v]

theorem leftVertexProbePoint_not_mem_arcVertices (v : ArcVertex K c) :
    leftVertexProbePoint K c v ∉ arcVertices K c := by
  classical
  intro hmem
  have herase : leftVertexProbePoint K c v ∈ (arcVertices K c).erase v.1 :=
    Finset.mem_erase.mpr ⟨leftVertexProbePoint_ne_vertex K c v, hmem⟩
  exact (leftVertexProbePoint_mem_isolation K c v).2 herase

theorem rightVertexProbePoint_not_mem_arcVertices (v : ArcVertex K c) :
    rightVertexProbePoint K c v ∉ arcVertices K c := by
  classical
  intro hmem
  have herase : rightVertexProbePoint K c v ∈ (arcVertices K c).erase v.1 :=
    Finset.mem_erase.mpr ⟨rightVertexProbePoint_ne_vertex K c v, hmem⟩
  exact (rightVertexProbePoint_mem_isolation K c v).2 herase

/-- The left local germ at a cut vertex, as a point of the endpoint complement. -/
noncomputable def leftVertexProbe (v : ArcVertex K c) : ArcVertexComplement K c :=
  ⟨leftVertexProbePoint K c v, leftVertexProbePoint_not_mem_arcVertices K c v⟩

/-- The right local germ at a cut vertex, as a point of the endpoint complement. -/
noncomputable def rightVertexProbe (v : ArcVertex K c) : ArcVertexComplement K c :=
  ⟨rightVertexProbePoint K c v, rightVertexProbePoint_not_mem_arcVertices K c v⟩

/-- Label of the open edge incident on the left side of a cut vertex. -/
noncomputable def leftIncidentEdge (v : ArcVertex K c) : ArcEdge K c :=
  ConnectedComponents.mk (leftVertexProbe K c v)

/-- Label of the open edge incident on the right side of a cut vertex. -/
noncomputable def rightIncidentEdge (v : ArcVertex K c) : ArcEdge K c :=
  ConnectedComponents.mk (rightVertexProbe K c v)

/-- The coordinate ball used to compare all edge germs incident at a cut vertex. -/
noncomputable def vertexBallNeighborhood (v : ArcVertex K c) :
    Set (K.BoundaryComponentType c) :=
  (realChartAt K c v.1).source ∩
    (realChartAt K c v.1) ⁻¹'
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v)

theorem isOpen_vertexBallNeighborhood (v : ArcVertex K c) :
    IsOpen (vertexBallNeighborhood K c v) :=
  (realChartAt K c v.1).isOpen_inter_preimage Metric.isOpen_ball

theorem vertex_mem_vertexBallNeighborhood (v : ArcVertex K c) :
    v.1 ∈ vertexBallNeighborhood K c v := by
  exact ⟨mem_chart_source ℝ v.1,
    Set.mem_preimage.mpr (Metric.mem_ball_self (vertexProbeRadius_pos K c v))⟩

theorem vertexBallNeighborhood_subset_isolation (v : ArcVertex K c) :
    vertexBallNeighborhood K c v ⊆ vertexIsolationNeighborhood K c v := by
  intro q hq
  have ht := ball_vertexProbeRadius_subset_coordinateNeighborhood K c v hq.2
  obtain ⟨w, hw, hwcoord⟩ := ht
  have hqw : q = w :=
    (realChartAt K c v.1).injOn hq.1 hw.1 hwcoord.symm
  simpa only [hqw] using hw

theorem chartSymm_mem_vertexIsolationNeighborhood (v : ArcVertex K c) {t : ℝ}
    (ht : t ∈ Metric.ball ((realChartAt K c v.1) v.1)
      (vertexProbeRadius K c v)) :
    (realChartAt K c v.1).symm t ∈ vertexIsolationNeighborhood K c v := by
  have ht' := ball_vertexProbeRadius_subset_coordinateNeighborhood K c v ht
  obtain ⟨q, hq, hqt⟩ := ht'
  have heq : (realChartAt K c v.1).symm t = q := by
    rw [← hqt]
    exact (realChartAt K c v.1).left_inv hq.1
  simpa only [heq] using hq

theorem chartSymm_not_mem_arcVertices (v : ArcVertex K c) {t : ℝ}
    (ht : t ∈ Metric.ball ((realChartAt K c v.1) v.1)
      (vertexProbeRadius K c v))
    (htne : t ≠ (realChartAt K c v.1) v.1) :
    (realChartAt K c v.1).symm t ∉ arcVertices K c := by
  classical
  intro hmem
  have hiso := chartSymm_mem_vertexIsolationNeighborhood K c v ht
  have hne : (realChartAt K c v.1).symm t ≠ v.1 := by
    intro h
    have := congrArg (realChartAt K c v.1) h
    rw [(realChartAt K c v.1).right_inv
      (ball_vertexProbeRadius_subset_chart_target K c v ht)] at this
    exact htne this
  exact hiso.2 (Finset.mem_erase.mpr ⟨hne, hmem⟩)

/-- Two nonvertex points on the same side of an isolating boundary chart determine the same
component of the cut complement. -/
theorem connectedComponents_mk_eq_of_same_vertex_side
    (v : ArcVertex K c) (q r : ArcVertexComplement K c)
    (hqsource : q.1 ∈ (realChartAt K c v.1).source)
    (hrsource : r.1 ∈ (realChartAt K c v.1).source)
    (hqball : (realChartAt K c v.1) q.1 ∈
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v))
    (hrball : (realChartAt K c v.1) r.1 ∈
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v))
    (hside : ((realChartAt K c v.1) q.1 < (realChartAt K c v.1) v.1 ∧
        (realChartAt K c v.1) r.1 < (realChartAt K c v.1) v.1) ∨
      ((realChartAt K c v.1) v.1 < (realChartAt K c v.1) q.1 ∧
        (realChartAt K c v.1) v.1 < (realChartAt K c v.1) r.1)) :
    ConnectedComponents.mk q = ConnectedComponents.mk r := by
  let I : Set ℝ := uIcc ((realChartAt K c v.1) q.1)
    ((realChartAt K c v.1) r.1)
  have hIball : I ⊆ Metric.ball ((realChartAt K c v.1) v.1)
      (vertexProbeRadius K c v) := by
    rw [show I = segment ℝ ((realChartAt K c v.1) q.1)
      ((realChartAt K c v.1) r.1) by
        simp only [I, segment_eq_uIcc]]
    exact (convex_ball ((realChartAt K c v.1) v.1)
      (vertexProbeRadius K c v)).segment_subset hqball hrball
  have hIne : ∀ t ∈ I, t ≠ (realChartAt K c v.1) v.1 := by
    intro t ht
    rw [mem_uIcc] at ht
    rcases hside with hleft | hright
    · rcases ht with ht | ht <;> linarith [hleft.1, hleft.2]
    · rcases ht with ht | ht <;> linarith [hright.1, hright.2]
  let S : Set (K.BoundaryComponentType c) :=
    (realChartAt K c v.1).symm '' I
  have hItarget : I ⊆ (realChartAt K c v.1).target :=
    hIball.trans (ball_vertexProbeRadius_subset_chart_target K c v)
  have hSpre : IsPreconnected S := by
    exact isPreconnected_uIcc.image _
      ((realChartAt K c v.1).symm.continuousOn.mono hItarget)
  have hSsub : S ⊆ (↑(arcVertices K c) : Set (K.BoundaryComponentType c))ᶜ := by
    rintro w ⟨t, ht, rfl⟩
    exact chartSymm_not_mem_arcVertices K c v (hIball ht) (hIne t ht)
  let T : Set (ArcVertexComplement K c) :=
    (Subtype.val : ArcVertexComplement K c → K.BoundaryComponentType c) ⁻¹' S
  have hvalT : (fun z : ArcVertexComplement K c => z.1) '' T = S := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hw
      exact ⟨⟨w, hSsub hw⟩, hw, rfl⟩
  have hTpre : IsPreconnected T := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    change IsPreconnected ((fun z : ArcVertexComplement K c => z.1) '' T)
    exact hvalT.symm ▸ hSpre
  have hqT : q ∈ T := by
    change q.1 ∈ S
    refine ⟨(realChartAt K c v.1) q.1, left_mem_uIcc, ?_⟩
    exact (realChartAt K c v.1).left_inv hqsource
  have hrT : r ∈ T := by
    change r.1 ∈ S
    refine ⟨(realChartAt K c v.1) r.1, right_mem_uIcc, ?_⟩
    exact (realChartAt K c v.1).left_inv hrsource
  exact ConnectedComponents.coe_eq_coe'.mpr
    (hTpre.subset_connectedComponent hrT hqT)

/-- An edge whose closure contains a cut vertex is one of the two local sides at that vertex. -/
theorem arcEdge_eq_leftIncident_or_rightIncident
    (e : ArcEdge K c) (v : ArcVertex K c)
    (hv : v.1 ∈ arcEdgeClosedCarrier K c e) :
    e = leftIncidentEdge K c v ∨ e = rightIncidentEdge K c v := by
  have hvClosure : v.1 ∈ closure (arcEdgeAmbientCarrier K c e) := hv
  obtain ⟨q, hqBall, hqEdge⟩ :=
    (mem_closure_iff.mp hvClosure) (vertexBallNeighborhood K c v)
      (isOpen_vertexBallNeighborhood K c v)
      (vertex_mem_vertexBallNeighborhood K c v)
  obtain ⟨q', hq'Edge, rfl⟩ := hqEdge
  have hqne : (realChartAt K c v.1) q'.1 ≠
      (realChartAt K c v.1) v.1 := by
    intro hcoord
    have hqv : q'.1 = v.1 :=
      (realChartAt K c v.1).injOn hqBall.1
        (mem_chart_source ℝ v.1) hcoord
    exact q'.2 (hqv.symm ▸ v.2)
  rcases hqne.lt_or_gt with hleft | hright
  · left
    have hprobeBall : (realChartAt K c v.1) (leftVertexProbe K c v).1 ∈
        Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
      change (realChartAt K c v.1) (leftVertexProbePoint K c v) ∈ _
      rw [realChartAt_leftVertexProbePoint]
      exact leftVertexProbeCoordinate_mem_ball K c v
    have hprobeLeft : (realChartAt K c v.1) (leftVertexProbe K c v).1 <
        (realChartAt K c v.1) v.1 := by
      change (realChartAt K c v.1) (leftVertexProbePoint K c v) < _
      rw [realChartAt_leftVertexProbePoint]
      linarith [vertexProbeRadius_pos K c v]
    have hsame := connectedComponents_mk_eq_of_same_vertex_side K c v q'
      (leftVertexProbe K c v) hqBall.1
      (leftVertexProbePoint_mem_isolation K c v).1 hqBall.2
      hprobeBall (Or.inl ⟨hleft, hprobeLeft⟩)
    rw [connectedComponents_mk_of_mem_arcEdgeCarrier K c e hq'Edge] at hsame
    exact hsame

  · right
    have hprobeBall : (realChartAt K c v.1) (rightVertexProbe K c v).1 ∈
        Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
      change (realChartAt K c v.1) (rightVertexProbePoint K c v) ∈ _
      rw [realChartAt_rightVertexProbePoint]
      exact rightVertexProbeCoordinate_mem_ball K c v
    have hprobeRight : (realChartAt K c v.1) v.1 <
        (realChartAt K c v.1) (rightVertexProbe K c v).1 := by
      change _ < (realChartAt K c v.1) (rightVertexProbePoint K c v)
      rw [realChartAt_rightVertexProbePoint]
      linarith [vertexProbeRadius_pos K c v]
    have hsame := connectedComponents_mk_eq_of_same_vertex_side K c v q'
      (rightVertexProbe K c v) hqBall.1
      (rightVertexProbePoint_mem_isolation K c v).1 hqBall.2
      hprobeBall (Or.inr ⟨hright, hprobeRight⟩)
    rw [connectedComponents_mk_of_mem_arcEdgeCarrier K c e hq'Edge] at hsame
    exact hsame

/-- The finite set of all local sides of all cut vertices enumerates the open edges. -/
noncomputable def incidentEdge : ArcVertex K c × Bool → ArcEdge K c
  | (v, false) => leftIncidentEdge K c v
  | (v, true) => rightIncidentEdge K c v

theorem incidentEdge_surjective : Function.Surjective (incidentEdge K c) := by
  intro e
  let v : ArcVertex K c :=
    ⟨arcEdgeLeftEndpoint K c e, arcEdgeLeftEndpoint_mem_arcVertices K c e⟩
  rcases arcEdge_eq_leftIncident_or_rightIncident K c e v
      (arcEdgeLeftEndpoint_mem_closure_ambientCarrier K c e) with h | h
  · exact ⟨(v, false), by simpa only [incidentEdge] using h.symm⟩
  · exact ⟨(v, true), by simpa only [incidentEdge] using h.symm⟩

/-- Removing the finite cut set leaves only finitely many open edges. -/
noncomputable instance arcEdgeFinite : Finite (ArcEdge K c) := by
  classical
  exact Finite.of_surjective (incidentEdge K c) (incidentEdge_surjective K c)

noncomputable instance arcEdgeFintype : Fintype (ArcEdge K c) :=
  Fintype.ofFinite (ArcEdge K c)

noncomputable instance arcEdgeDecidableEq : DecidableEq (ArcEdge K c) :=
  Classical.decEq (ArcEdge K c)

theorem mem_arcEdgeCarrier_of_mk_eq (q : ArcVertexComplement K c)
    (e : ArcEdge K c) (hqe : ConnectedComponents.mk q = e) :
    q ∈ arcEdgeCarrier K c e := by
  apply ConnectedComponents.coe_eq_coe'.mp
  exact hqe.trans (connectedComponents_mk_arcEdgeRepresentative K c e).symm

/-- The punctured interval immediately to the left of a cut vertex. -/
noncomputable def leftVertexSide (v : ArcVertex K c) :
    Set (K.BoundaryComponentType c) :=
  (realChartAt K c v.1).symm ''
    Ioo ((realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2)
      ((realChartAt K c v.1) v.1)

/-- The punctured interval immediately to the right of a cut vertex. -/
noncomputable def rightVertexSide (v : ArcVertex K c) :
    Set (K.BoundaryComponentType c) :=
  (realChartAt K c v.1).symm ''
    Ioo ((realChartAt K c v.1) v.1)
      ((realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2)

theorem leftVertexSide_coordinate_subset_ball (v : ArcVertex K c) :
    Ioo ((realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2)
        ((realChartAt K c v.1) v.1) ⊆
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
  intro t ht
  rcases ht with ⟨htl, htr⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [vertexProbeRadius_pos K c v]

theorem rightVertexSide_coordinate_subset_ball (v : ArcVertex K c) :
    Ioo ((realChartAt K c v.1) v.1)
        ((realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2) ⊆
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
  intro t ht
  rcases ht with ⟨htl, htr⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [vertexProbeRadius_pos K c v]

theorem leftVertexSide_coordinate_subset_target (v : ArcVertex K c) :
    Ioo ((realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2)
        ((realChartAt K c v.1) v.1) ⊆
      (realChartAt K c v.1).target :=
  (leftVertexSide_coordinate_subset_ball K c v).trans
    (ball_vertexProbeRadius_subset_chart_target K c v)

theorem rightVertexSide_coordinate_subset_target (v : ArcVertex K c) :
    Ioo ((realChartAt K c v.1) v.1)
        ((realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2) ⊆
      (realChartAt K c v.1).target :=
  (rightVertexSide_coordinate_subset_ball K c v).trans
    (ball_vertexProbeRadius_subset_chart_target K c v)

theorem realChartAt_isImage_leftVertexSide (v : ArcVertex K c) :
    (realChartAt K c v.1).IsImage (leftVertexSide K c v)
      (Ioo ((realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2)
        ((realChartAt K c v.1) v.1)) := by
  intro q hqSource
  constructor
  · intro hq
    exact ⟨(realChartAt K c v.1) q, hq,
      (realChartAt K c v.1).left_inv hqSource⟩
  · rintro ⟨t, ht, rfl⟩
    rw [(realChartAt K c v.1).right_inv
      (leftVertexSide_coordinate_subset_target K c v ht)]
    exact ht

theorem realChartAt_isImage_rightVertexSide (v : ArcVertex K c) :
    (realChartAt K c v.1).IsImage (rightVertexSide K c v)
      (Ioo ((realChartAt K c v.1) v.1)
        ((realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2)) := by
  intro q hqSource
  constructor
  · intro hq
    exact ⟨(realChartAt K c v.1) q, hq,
      (realChartAt K c v.1).left_inv hqSource⟩
  · rintro ⟨t, ht, rfl⟩
    rw [(realChartAt K c v.1).right_inv
      (rightVertexSide_coordinate_subset_target K c v ht)]
    exact ht

theorem leftVertexSide_subset_incidentEdge (v : ArcVertex K c) :
    leftVertexSide K c v ⊆ arcEdgeAmbientCarrier K c (leftIncidentEdge K c v) := by
  rintro q ⟨t, ht, rfl⟩
  have htBall := leftVertexSide_coordinate_subset_ball K c v ht
  have htTarget := leftVertexSide_coordinate_subset_target K c v ht
  let q' : ArcVertexComplement K c :=
    ⟨(realChartAt K c v.1).symm t,
      chartSymm_not_mem_arcVertices K c v htBall (ne_of_lt ht.2)⟩
  have hqSource : q'.1 ∈ (realChartAt K c v.1).source :=
    (realChartAt K c v.1).mapsTo_symm htTarget
  have hqBall : (realChartAt K c v.1) q'.1 ∈
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
    change (realChartAt K c v.1) ((realChartAt K c v.1).symm t) ∈ _
    rw [(realChartAt K c v.1).right_inv htTarget]
    exact htBall
  have hprobeBall : (realChartAt K c v.1) (leftVertexProbe K c v).1 ∈
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
    change (realChartAt K c v.1) (leftVertexProbePoint K c v) ∈ _
    rw [realChartAt_leftVertexProbePoint]
    exact leftVertexProbeCoordinate_mem_ball K c v
  have hside :
      (realChartAt K c v.1) q'.1 < (realChartAt K c v.1) v.1 ∧
        (realChartAt K c v.1) (leftVertexProbe K c v).1 <
          (realChartAt K c v.1) v.1 := by
    constructor
    · change (realChartAt K c v.1) ((realChartAt K c v.1).symm t) < _
      rw [(realChartAt K c v.1).right_inv htTarget]
      exact ht.2
    · change (realChartAt K c v.1) (leftVertexProbePoint K c v) < _
      rw [realChartAt_leftVertexProbePoint]
      linarith [vertexProbeRadius_pos K c v]
  have hmk := connectedComponents_mk_eq_of_same_vertex_side K c v q'
    (leftVertexProbe K c v) hqSource
    (leftVertexProbePoint_mem_isolation K c v).1 hqBall hprobeBall (Or.inl hside)
  change ConnectedComponents.mk q' = leftIncidentEdge K c v at hmk
  exact ⟨q', mem_arcEdgeCarrier_of_mk_eq K c q' _ hmk, rfl⟩

theorem rightVertexSide_subset_incidentEdge (v : ArcVertex K c) :
    rightVertexSide K c v ⊆ arcEdgeAmbientCarrier K c (rightIncidentEdge K c v) := by
  rintro q ⟨t, ht, rfl⟩
  have htBall := rightVertexSide_coordinate_subset_ball K c v ht
  have htTarget := rightVertexSide_coordinate_subset_target K c v ht
  let q' : ArcVertexComplement K c :=
    ⟨(realChartAt K c v.1).symm t,
      chartSymm_not_mem_arcVertices K c v htBall (ne_of_gt ht.1)⟩
  have hqSource : q'.1 ∈ (realChartAt K c v.1).source :=
    (realChartAt K c v.1).mapsTo_symm htTarget
  have hqBall : (realChartAt K c v.1) q'.1 ∈
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
    change (realChartAt K c v.1) ((realChartAt K c v.1).symm t) ∈ _
    rw [(realChartAt K c v.1).right_inv htTarget]
    exact htBall
  have hprobeBall : (realChartAt K c v.1) (rightVertexProbe K c v).1 ∈
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
    change (realChartAt K c v.1) (rightVertexProbePoint K c v) ∈ _
    rw [realChartAt_rightVertexProbePoint]
    exact rightVertexProbeCoordinate_mem_ball K c v
  have hside :
      (realChartAt K c v.1) v.1 < (realChartAt K c v.1) q'.1 ∧
        (realChartAt K c v.1) v.1 <
          (realChartAt K c v.1) (rightVertexProbe K c v).1 := by
    constructor
    · change _ < (realChartAt K c v.1) ((realChartAt K c v.1).symm t)
      rw [(realChartAt K c v.1).right_inv htTarget]
      exact ht.1
    · change _ < (realChartAt K c v.1) (rightVertexProbePoint K c v)
      rw [realChartAt_rightVertexProbePoint]
      linarith [vertexProbeRadius_pos K c v]
  have hmk := connectedComponents_mk_eq_of_same_vertex_side K c v q'
    (rightVertexProbe K c v) hqSource
    (rightVertexProbePoint_mem_isolation K c v).1 hqBall hprobeBall (Or.inr hside)
  change ConnectedComponents.mk q' = rightIncidentEdge K c v at hmk
  exact ⟨q', mem_arcEdgeCarrier_of_mk_eq K c q' _ hmk, rfl⟩

theorem vertex_mem_closure_leftIncidentEdge (v : ArcVertex K c) :
    v.1 ∈ arcEdgeClosedCarrier K c (leftIncidentEdge K c v) := by
  apply closure_mono (leftVertexSide_subset_incidentEdge K c v)
  apply (realChartAt_isImage_leftVertexSide K c v).closure.apply_mem_iff
    (mem_chart_source ℝ v.1) |>.mp
  rw [closure_Ioo (show
    (realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2 ≠
      (realChartAt K c v.1) v.1 by
        linarith [vertexProbeRadius_pos K c v])]
  exact right_mem_Icc.mpr (by linarith [vertexProbeRadius_pos K c v])

theorem vertex_mem_closure_rightIncidentEdge (v : ArcVertex K c) :
    v.1 ∈ arcEdgeClosedCarrier K c (rightIncidentEdge K c v) := by
  apply closure_mono (rightVertexSide_subset_incidentEdge K c v)
  apply (realChartAt_isImage_rightVertexSide K c v).closure.apply_mem_iff
    (mem_chart_source ℝ v.1) |>.mp
  rw [closure_Ioo (show
    (realChartAt K c v.1) v.1 ≠
      (realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2 by
        linarith [vertexProbeRadius_pos K c v])]
  exact left_mem_Icc.mpr (by linarith [vertexProbeRadius_pos K c v])

/-- A cut vertex in the closure of an edge is one of that edge's two interval endpoints. -/
theorem arcVertex_eq_arcEdgeLeftEndpoint_or_rightEndpoint
    (e : ArcEdge K c) (v : ArcVertex K c)
    (hv : v.1 ∈ arcEdgeClosedCarrier K c e) :
    v.1 = arcEdgeLeftEndpoint K c e ∨
      v.1 = arcEdgeRightEndpoint K c e := by
  rw [arcEdgeClosedCarrier_eq_open_union_endpoints K c e] at hv
  rcases hv with hvOpen | hvEndpoints
  · obtain ⟨q, hq, hqv⟩ := hvOpen
    exfalso
    exact q.2 (hqv ▸ v.2)
  · simpa only [mem_insert_iff, mem_singleton_iff] using hvEndpoints

theorem leftVertexProbePoint_mem_leftIncidentEdge (v : ArcVertex K c) :
    leftVertexProbePoint K c v ∈
      arcEdgeAmbientCarrier K c (leftIncidentEdge K c v) := by
  refine ⟨leftVertexProbe K c v, ?_, rfl⟩
  exact mem_arcEdgeCarrier_of_mk_eq K c _ _ rfl

theorem rightVertexProbePoint_mem_rightIncidentEdge (v : ArcVertex K c) :
    rightVertexProbePoint K c v ∈
      arcEdgeAmbientCarrier K c (rightIncidentEdge K c v) := by
  refine ⟨rightVertexProbe K c v, ?_, rfl⟩
  exact mem_arcEdgeCarrier_of_mk_eq K c _ _ rfl

/-- The closed coordinate interval spanning the two local germs at a cut vertex. -/
noncomputable def vertexClosedCoordinateInterval (v : ArcVertex K c) : Set ℝ :=
  Icc ((realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2)
    ((realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2)

theorem vertexClosedCoordinateInterval_subset_ball (v : ArcVertex K c) :
    vertexClosedCoordinateInterval K c v ⊆
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v) := by
  intro t ht
  rcases ht with ⟨htl, htr⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [vertexProbeRadius_pos K c v]

theorem vertexClosedCoordinateInterval_subset_target (v : ArcVertex K c) :
    vertexClosedCoordinateInterval K c v ⊆
      (realChartAt K c v.1).target :=
  (vertexClosedCoordinateInterval_subset_ball K c v).trans
    (ball_vertexProbeRadius_subset_chart_target K c v)

theorem chartSymm_vertexCoordinate (v : ArcVertex K c) :
    (realChartAt K c v.1).symm ((realChartAt K c v.1) v.1) = v.1 :=
  (realChartAt K c v.1).left_inv (mem_chart_source ℝ v.1)

/-- If the two local sides had the same edge label, its closed interval would contain the whole
small coordinate interval across the cut vertex. -/
theorem image_vertexClosedCoordinateInterval_subset_closedIncidentEdge
    (v : ArcVertex K c)
    (h : leftIncidentEdge K c v = rightIncidentEdge K c v) :
    (realChartAt K c v.1).symm '' vertexClosedCoordinateInterval K c v ⊆
      arcEdgeClosedCarrier K c (leftIncidentEdge K c v) := by
  rintro q ⟨t, ht, rfl⟩
  let a := (realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2
  let b := (realChartAt K c v.1) v.1
  let d := (realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2
  change t ∈ Icc a d at ht
  rcases lt_trichotomy t b with htb | htb | hbt
  · by_cases hta : t = a
    · subst t
      apply subset_closure
      simpa only [a, leftVertexProbePoint] using
        leftVertexProbePoint_mem_leftIncidentEdge K c v
    · apply subset_closure
      apply leftVertexSide_subset_incidentEdge K c v
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), htb⟩, rfl⟩
  · subst t
    simpa only [b, chartSymm_vertexCoordinate] using
      vertex_mem_closure_leftIncidentEdge K c v
  · by_cases htd : t = d
    · subst t
      apply subset_closure
      rw [h]
      simpa only [d, rightVertexProbePoint] using
        rightVertexProbePoint_mem_rightIncidentEdge K c v
    · apply subset_closure
      rw [h]
      apply rightVertexSide_subset_incidentEdge K c v
      refine ⟨t, ⟨hbt, lt_of_le_of_ne ht.2 htd⟩, rfl⟩

/-- Change from the isolating coordinate at a vertex to the selected interval coordinate of its
left incident edge. -/
noncomputable def vertexToLeftIncidentEdgeTransition (v : ArcVertex K c) :
    OpenPartialHomeomorph ℝ ℝ :=
  (realChartAt K c v.1).symm.trans
    (realChartAt K c (arcEdgeCenter K c (leftIncidentEdge K c v)))

theorem vertexClosedCoordinateInterval_subset_transition_source
    (v : ArcVertex K c)
    (h : leftIncidentEdge K c v = rightIncidentEdge K c v) :
    vertexClosedCoordinateInterval K c v ⊆
      (vertexToLeftIncidentEdgeTransition K c v).source := by
  intro t ht
  rw [vertexToLeftIncidentEdgeTransition, OpenPartialHomeomorph.trans_source]
  refine ⟨vertexClosedCoordinateInterval_subset_target K c v ht, ?_⟩
  apply arcEdgeClosedCarrier_subset_chart_source K c (leftIncidentEdge K c v)
  exact image_vertexClosedCoordinateInterval_subset_closedIncidentEdge K c v h
    ⟨t, ht, rfl⟩

/-- The transition across a vertex is monotone in one of the two possible orientations. -/
theorem vertexTransition_strictMonoOn_or_strictAntiOn
    (v : ArcVertex K c)
    (h : leftIncidentEdge K c v = rightIncidentEdge K c v) :
    StrictMonoOn (vertexToLeftIncidentEdgeTransition K c v)
        (vertexClosedCoordinateInterval K c v) ∨
      StrictAntiOn (vertexToLeftIncidentEdgeTransition K c v)
        (vertexClosedCoordinateInterval K c v) := by
  let a := (realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2
  let d := (realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2
  have had : a < d := by
    dsimp only [a, d]
    linarith [vertexProbeRadius_pos K c v]
  change StrictMonoOn (vertexToLeftIncidentEdgeTransition K c v) (Icc a d) ∨
    StrictAntiOn (vertexToLeftIncidentEdgeTransition K c v) (Icc a d)
  apply ContinuousOn.strictMonoOn_of_injOn_Icc' had.le
  · exact (vertexToLeftIncidentEdgeTransition K c v).continuousOn.mono
      (vertexClosedCoordinateInterval_subset_transition_source K c v h)
  · exact (vertexToLeftIncidentEdgeTransition K c v).injOn.mono
      (vertexClosedCoordinateInterval_subset_transition_source K c v h)

theorem vertexTransition_leftProbe (v : ArcVertex K c) :
    vertexToLeftIncidentEdgeTransition K c v
        ((realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2) =
      (realChartAt K c (arcEdgeCenter K c (leftIncidentEdge K c v)))
        (leftVertexProbePoint K c v) :=
  rfl

theorem vertexTransition_vertex (v : ArcVertex K c) :
    vertexToLeftIncidentEdgeTransition K c v
        ((realChartAt K c v.1) v.1) =
      (realChartAt K c (arcEdgeCenter K c (leftIncidentEdge K c v))) v.1 := by
  rw [vertexToLeftIncidentEdgeTransition, OpenPartialHomeomorph.trans_apply,
    chartSymm_vertexCoordinate]

theorem vertexTransition_rightProbe (v : ArcVertex K c) :
    vertexToLeftIncidentEdgeTransition K c v
        ((realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2) =
      (realChartAt K c (arcEdgeCenter K c (leftIncidentEdge K c v)))
        (rightVertexProbePoint K c v) :=
  rfl

/-- The two chart-side germs at a cut vertex belong to distinct open edges. -/
theorem leftIncidentEdge_ne_rightIncidentEdge (v : ArcVertex K c) :
    leftIncidentEdge K c v ≠ rightIncidentEdge K c v := by
  intro h
  let e := leftIncidentEdge K c v
  let a := (realChartAt K c v.1) v.1 - vertexProbeRadius K c v / 2
  let b := (realChartAt K c v.1) v.1
  let d := (realChartAt K c v.1) v.1 + vertexProbeRadius K c v / 2
  let T := vertexToLeftIncidentEdgeTransition K c v
  have hab : a < b := by
    dsimp only [a, b]
    linarith [vertexProbeRadius_pos K c v]
  have hbd : b < d := by
    dsimp only [b, d]
    linarith [vertexProbeRadius_pos K c v]
  have had : a < d := hab.trans hbd
  have ha : a ∈ vertexClosedCoordinateInterval K c v := by
    exact left_mem_Icc.mpr had.le
  have hb : b ∈ vertexClosedCoordinateInterval K c v := by
    exact ⟨hab.le, hbd.le⟩
  have hd : d ∈ vertexClosedCoordinateInterval K c v := by
    exact right_mem_Icc.mpr had.le
  have hstraddle :
      (T a < T b ∧ T b < T d) ∨ (T d < T b ∧ T b < T a) := by
    rcases vertexTransition_strictMonoOn_or_strictAntiOn K c v h with hm | ha'
    · exact Or.inl ⟨hm ha hb hab, hm hb hd hbd⟩
    · exact Or.inr ⟨ha' hb hd hbd, ha' ha hb hab⟩
  have hleftMem : leftVertexProbePoint K c v ∈ arcEdgeAmbientCarrier K c e := by
    exact leftVertexProbePoint_mem_leftIncidentEdge K c v
  have hrightMem : rightVertexProbePoint K c v ∈ arcEdgeAmbientCarrier K c e := by
    change rightVertexProbePoint K c v ∈
      arcEdgeAmbientCarrier K c (leftIncidentEdge K c v)
    rw [h]
    exact rightVertexProbePoint_mem_rightIncidentEdge K c v
  have hTaMem : T a ∈ arcEdgeCoordinateSet K c e := by
    refine ⟨leftVertexProbePoint K c v, hleftMem, ?_⟩
    exact (vertexTransition_leftProbe K c v).symm
  have hTdMem : T d ∈ arcEdgeCoordinateSet K c e := by
    refine ⟨rightVertexProbePoint K c v, hrightMem, ?_⟩
    exact (vertexTransition_rightProbe K c v).symm
  rcases arcVertex_eq_arcEdgeLeftEndpoint_or_rightEndpoint K c e v
      (vertex_mem_closure_leftIncidentEdge K c v) with hvLeft | hvRight
  · have hTb : T b = arcEdgeInf K c e := by
      calc
        T b = (realChartAt K c (arcEdgeCenter K c e)) v.1 := by
          exact vertexTransition_vertex K c v
        _ = (realChartAt K c (arcEdgeCenter K c e))
              (arcEdgeLeftEndpoint K c e) := congrArg _ hvLeft
        _ = arcEdgeInf K c e := realChartAt_arcEdgeLeftEndpoint K c e
    have hInfA := arcEdgeInf_lt_of_mem K c e hTaMem
    have hInfD := arcEdgeInf_lt_of_mem K c e hTdMem
    rcases hstraddle with hs | hs
    · rw [hTb] at hs
      exact (not_lt_of_ge hInfA.le hs.1)
    · rw [hTb] at hs
      exact (not_lt_of_ge hInfD.le hs.1)
  · have hTb : T b = arcEdgeSup K c e := by
      calc
        T b = (realChartAt K c (arcEdgeCenter K c e)) v.1 := by
          exact vertexTransition_vertex K c v
        _ = (realChartAt K c (arcEdgeCenter K c e))
              (arcEdgeRightEndpoint K c e) := congrArg _ hvRight
        _ = arcEdgeSup K c e := realChartAt_arcEdgeRightEndpoint K c e
    have hASup := lt_arcEdgeSup_of_mem K c e hTaMem
    have hDSup := lt_arcEdgeSup_of_mem K c e hTdMem
    rcases hstraddle with hs | hs
    · rw [hTb] at hs
      exact (not_lt_of_ge hDSup.le hs.2)
    · rw [hTb] at hs
      exact (not_lt_of_ge hASup.le hs.2)

/-- Left endpoint of an edge, retaining its membership in the finite vertex set. -/
noncomputable def arcEdgeLeftVertex (e : ArcEdge K c) : ArcVertex K c :=
  ⟨arcEdgeLeftEndpoint K c e, arcEdgeLeftEndpoint_mem_arcVertices K c e⟩

/-- Right endpoint of an edge, retaining its membership in the finite vertex set. -/
noncomputable def arcEdgeRightVertex (e : ArcEdge K c) : ArcVertex K c :=
  ⟨arcEdgeRightEndpoint K c e, arcEdgeRightEndpoint_mem_arcVertices K c e⟩

theorem arcEdgeLeftVertex_ne_rightVertex (e : ArcEdge K c) :
    arcEdgeLeftVertex K c e ≠ arcEdgeRightVertex K c e := by
  intro h
  exact arcEdgeLeftEndpoint_ne_rightEndpoint K c e (congrArg Subtype.val h)

theorem arcEdgeLeftVertex_mem_closedCarrier (e : ArcEdge K c) :
    (arcEdgeLeftVertex K c e).1 ∈ arcEdgeClosedCarrier K c e :=
  arcEdgeLeftEndpoint_mem_closure_ambientCarrier K c e

theorem arcEdgeRightVertex_mem_closedCarrier (e : ArcEdge K c) :
    (arcEdgeRightVertex K c e).1 ∈ arcEdgeClosedCarrier K c e :=
  arcEdgeRightEndpoint_mem_closure_ambientCarrier K c e

/-- Exact degree-two incidence statement at every cut vertex. -/
theorem arcVertex_mem_closedCarrier_iff (e : ArcEdge K c) (v : ArcVertex K c) :
    v.1 ∈ arcEdgeClosedCarrier K c e ↔
      e = leftIncidentEdge K c v ∨ e = rightIncidentEdge K c v := by
  constructor
  · exact arcEdge_eq_leftIncident_or_rightIncident K c e v
  · rintro (rfl | rfl)
    · exact vertex_mem_closure_leftIncidentEdge K c v
    · exact vertex_mem_closure_rightIncidentEdge K c v

/-- Every edge endpoint is incident to precisely one other edge. -/
noncomputable def otherIncidentEdge (v : ArcVertex K c) (e : ArcEdge K c) :
    ArcEdge K c := by
  classical
  exact if e = leftIncidentEdge K c v then rightIncidentEdge K c v
    else leftIncidentEdge K c v

theorem otherIncidentEdge_mem_closedCarrier (v : ArcVertex K c) (e : ArcEdge K c) :
    v.1 ∈ arcEdgeClosedCarrier K c (otherIncidentEdge K c v e) := by
  classical
  rw [otherIncidentEdge]
  split_ifs
  · exact vertex_mem_closure_rightIncidentEdge K c v
  · exact vertex_mem_closure_leftIncidentEdge K c v

theorem otherIncidentEdge_ne_of_mem (v : ArcVertex K c) (e : ArcEdge K c)
    (he : v.1 ∈ arcEdgeClosedCarrier K c e) :
    otherIncidentEdge K c v e ≠ e := by
  classical
  rw [arcVertex_mem_closedCarrier_iff K c e v] at he
  rcases he with rfl | rfl
  · rw [otherIncidentEdge, if_pos rfl]
    exact (leftIncidentEdge_ne_rightIncidentEdge K c v).symm
  · rw [otherIncidentEdge, if_neg (leftIncidentEdge_ne_rightIncidentEdge K c v).symm]
    exact leftIncidentEdge_ne_rightIncidentEdge K c v

theorem otherIncidentEdge_otherIncidentEdge (v : ArcVertex K c) (e : ArcEdge K c)
    (he : v.1 ∈ arcEdgeClosedCarrier K c e) :
    otherIncidentEdge K c v (otherIncidentEdge K c v e) = e := by
  classical
  rw [arcVertex_mem_closedCarrier_iff K c e v] at he
  rcases he with rfl | rfl
  · simp [otherIncidentEdge,
      (leftIncidentEdge_ne_rightIncidentEdge K c v).symm]
  · simp [otherIncidentEdge,
      (leftIncidentEdge_ne_rightIncidentEdge K c v).symm]

/-- Relative to either incident edge, the only incident choices at a vertex are that edge and
its uniquely determined partner. -/
theorem arcEdge_eq_or_eq_otherIncidentEdge (v : ArcVertex K c)
    (e f : ArcEdge K c)
    (he : v.1 ∈ arcEdgeClosedCarrier K c e)
    (hf : v.1 ∈ arcEdgeClosedCarrier K c f) :
    f = e ∨ f = otherIncidentEdge K c v e := by
  rw [arcVertex_mem_closedCarrier_iff K c e v] at he
  rw [arcVertex_mem_closedCarrier_iff K c f v] at hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp [otherIncidentEdge])
  · exact Or.inr (by
      simp [otherIncidentEdge,
        (leftIncidentEdge_ne_rightIncidentEdge K c v).symm])
  · exact Or.inl rfl

/-- An oriented edge.  `false` traverses from its selected left endpoint to its right endpoint;
`true` traverses it in the reverse direction. -/
abbrev OrientedArcEdge := ArcEdge K c × Bool

noncomputable def orientedArcEdgeStart (d : OrientedArcEdge K c) : ArcVertex K c :=
  if d.2 then arcEdgeRightVertex K c d.1 else arcEdgeLeftVertex K c d.1

noncomputable def orientedArcEdgeFinish (d : OrientedArcEdge K c) : ArcVertex K c :=
  if d.2 then arcEdgeLeftVertex K c d.1 else arcEdgeRightVertex K c d.1

def reverseOrientedArcEdge (d : OrientedArcEdge K c) : OrientedArcEdge K c :=
  (d.1, !d.2)

@[simp]
theorem reverseOrientedArcEdge_fst (d : OrientedArcEdge K c) :
    (reverseOrientedArcEdge K c d).1 = d.1 := rfl

@[simp]
theorem reverseOrientedArcEdge_reverseOrientedArcEdge (d : OrientedArcEdge K c) :
    reverseOrientedArcEdge K c (reverseOrientedArcEdge K c d) = d := by
  cases d with
  | mk e b => cases b <;> rfl

@[simp]
theorem orientedArcEdgeStart_reverse (d : OrientedArcEdge K c) :
    orientedArcEdgeStart K c (reverseOrientedArcEdge K c d) =
      orientedArcEdgeFinish K c d := by
  cases d with
  | mk e b => cases b <;> rfl

@[simp]
theorem orientedArcEdgeFinish_reverse (d : OrientedArcEdge K c) :
    orientedArcEdgeFinish K c (reverseOrientedArcEdge K c d) =
      orientedArcEdgeStart K c d := by
  cases d with
  | mk e b => cases b <;> rfl

theorem orientedArcEdgeStart_mem_closedCarrier (d : OrientedArcEdge K c) :
    (orientedArcEdgeStart K c d).1 ∈ arcEdgeClosedCarrier K c d.1 := by
  cases d with
  | mk e b =>
      cases b
      · exact arcEdgeLeftVertex_mem_closedCarrier K c e
      · exact arcEdgeRightVertex_mem_closedCarrier K c e

theorem orientedArcEdgeFinish_mem_closedCarrier (d : OrientedArcEdge K c) :
    (orientedArcEdgeFinish K c d).1 ∈ arcEdgeClosedCarrier K c d.1 := by
  cases d with
  | mk e b =>
      cases b
      · exact arcEdgeRightVertex_mem_closedCarrier K c e
      · exact arcEdgeLeftVertex_mem_closedCarrier K c e

theorem orientedArcEdgeStart_ne_finish (d : OrientedArcEdge K c) :
    orientedArcEdgeStart K c d ≠ orientedArcEdgeFinish K c d := by
  cases d with
  | mk e b =>
      cases b
      · exact arcEdgeLeftVertex_ne_rightVertex K c e
      · exact (arcEdgeLeftVertex_ne_rightVertex K c e).symm

/-- Orient an incident edge so that it starts at the specified vertex. -/
noncomputable def orientedArcEdgeFrom (v : ArcVertex K c) (e : ArcEdge K c)
    (_hv : v.1 ∈ arcEdgeClosedCarrier K c e) : OrientedArcEdge K c := by
  classical
  exact (e, if v = arcEdgeLeftVertex K c e then false else true)

@[simp]
theorem orientedArcEdgeFrom_fst (v : ArcVertex K c) (e : ArcEdge K c)
    (hv : v.1 ∈ arcEdgeClosedCarrier K c e) :
    (orientedArcEdgeFrom K c v e hv).1 = e := by
  simp [orientedArcEdgeFrom]

@[simp]
theorem orientedArcEdgeStart_from (v : ArcVertex K c) (e : ArcEdge K c)
    (hv : v.1 ∈ arcEdgeClosedCarrier K c e) :
    orientedArcEdgeStart K c (orientedArcEdgeFrom K c v e hv) = v := by
  classical
  rw [orientedArcEdgeFrom]
  split_ifs with h
  · simpa only [orientedArcEdgeStart, Bool.false_eq_true, ↓reduceIte] using h.symm
  · have hvEndpoint := arcVertex_eq_arcEdgeLeftEndpoint_or_rightEndpoint K c e v hv
    have hvRight : v = arcEdgeRightVertex K c e := by
      rcases hvEndpoint with hvLeft | hvRight
      · exact (h (Subtype.ext hvLeft)).elim
      · exact Subtype.ext hvRight
    simpa only [orientedArcEdgeStart, ↓reduceIte] using hvRight.symm

/-- Reorienting an edge from its finishing vertex and then reversing recovers the original
orientation. -/
theorem reverse_orientedArcEdgeFrom_finish (d : OrientedArcEdge K c) :
    reverseOrientedArcEdge K c
        (orientedArcEdgeFrom K c (orientedArcEdgeFinish K c d) d.1
          (orientedArcEdgeFinish_mem_closedCarrier K c d)) = d := by
  classical
  cases d with
  | mk e b =>
      cases b
      · simp [orientedArcEdgeFinish, orientedArcEdgeFrom, reverseOrientedArcEdge,
          (arcEdgeLeftVertex_ne_rightVertex K c e).symm]
      · simp [orientedArcEdgeFinish, orientedArcEdgeFrom, reverseOrientedArcEdge]

theorem orientedArcEdge_ext_of_fst_start {d₁ d₂ : OrientedArcEdge K c}
    (hedge : d₁.1 = d₂.1)
    (hstart : orientedArcEdgeStart K c d₁ = orientedArcEdgeStart K c d₂) :
    d₁ = d₂ := by
  obtain ⟨e₁, b₁⟩ := d₁
  obtain ⟨e₂, b₂⟩ := d₂
  dsimp only at hedge
  subst e₂
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    exact arcEdgeLeftVertex_ne_rightVertex K c e₁ hstart
  · exfalso
    exact (arcEdgeLeftVertex_ne_rightVertex K c e₁) hstart.symm
  · rfl

theorem orientedArcEdge_ext_of_fst_finish {d₁ d₂ : OrientedArcEdge K c}
    (hedge : d₁.1 = d₂.1)
    (hfinish : orientedArcEdgeFinish K c d₁ = orientedArcEdgeFinish K c d₂) :
    d₁ = d₂ := by
  obtain ⟨e₁, b₁⟩ := d₁
  obtain ⟨e₂, b₂⟩ := d₂
  dsimp only at hedge
  subst e₂
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    exact (arcEdgeLeftVertex_ne_rightVertex K c e₁) hfinish.symm
  · exfalso
    exact (arcEdgeLeftVertex_ne_rightVertex K c e₁) hfinish
  · rfl

/-- Continue an oriented edge through its finishing vertex along the unique other edge. -/
noncomputable def nextOrientedArcEdge (d : OrientedArcEdge K c) :
    OrientedArcEdge K c :=
  orientedArcEdgeFrom K c (orientedArcEdgeFinish K c d)
    (otherIncidentEdge K c (orientedArcEdgeFinish K c d) d.1)
    (otherIncidentEdge_mem_closedCarrier K c (orientedArcEdgeFinish K c d) d.1)

@[simp]
theorem nextOrientedArcEdge_fst (d : OrientedArcEdge K c) :
    (nextOrientedArcEdge K c d).1 =
      otherIncidentEdge K c (orientedArcEdgeFinish K c d) d.1 :=
  orientedArcEdgeFrom_fst K c _ _ _

@[simp]
theorem nextOrientedArcEdge_start (d : OrientedArcEdge K c) :
    orientedArcEdgeStart K c (nextOrientedArcEdge K c d) =
      orientedArcEdgeFinish K c d :=
  orientedArcEdgeStart_from K c _ _ _

/-- Reverse continuation through the starting vertex. -/
noncomputable def previousOrientedArcEdge (d : OrientedArcEdge K c) :
    OrientedArcEdge K c :=
  reverseOrientedArcEdge K c
    (orientedArcEdgeFrom K c (orientedArcEdgeStart K c d)
      (otherIncidentEdge K c (orientedArcEdgeStart K c d) d.1)
      (otherIncidentEdge_mem_closedCarrier K c (orientedArcEdgeStart K c d) d.1))

@[simp]
theorem previousOrientedArcEdge_fst (d : OrientedArcEdge K c) :
    (previousOrientedArcEdge K c d).1 =
      otherIncidentEdge K c (orientedArcEdgeStart K c d) d.1 := by
  rw [previousOrientedArcEdge, reverseOrientedArcEdge_fst,
    orientedArcEdgeFrom_fst]

@[simp]
theorem previousOrientedArcEdge_finish (d : OrientedArcEdge K c) :
    orientedArcEdgeFinish K c (previousOrientedArcEdge K c d) =
      orientedArcEdgeStart K c d := by
  rw [previousOrientedArcEdge, orientedArcEdgeFinish_reverse,
    orientedArcEdgeStart_from]

theorem previous_nextOrientedArcEdge (d : OrientedArcEdge K c) :
    previousOrientedArcEdge K c (nextOrientedArcEdge K c d) = d := by
  apply orientedArcEdge_ext_of_fst_finish (K := K) (c := c)
  · rw [previousOrientedArcEdge_fst, nextOrientedArcEdge_start,
      nextOrientedArcEdge_fst]
    exact otherIncidentEdge_otherIncidentEdge K c
      (orientedArcEdgeFinish K c d) d.1
      (orientedArcEdgeFinish_mem_closedCarrier K c d)
  · rw [previousOrientedArcEdge_finish, nextOrientedArcEdge_start]

theorem next_previousOrientedArcEdge (d : OrientedArcEdge K c) :
    nextOrientedArcEdge K c (previousOrientedArcEdge K c d) = d := by
  apply orientedArcEdge_ext_of_fst_start (K := K) (c := c)
  · rw [nextOrientedArcEdge_fst, previousOrientedArcEdge_finish,
      previousOrientedArcEdge_fst]
    exact otherIncidentEdge_otherIncidentEdge K c
      (orientedArcEdgeStart K c d) d.1
      (orientedArcEdgeStart_mem_closedCarrier K c d)
  · rw [nextOrientedArcEdge_start, previousOrientedArcEdge_finish]

/-- The successor operation on oriented edges is a permutation. -/
noncomputable def orientedArcEdgeSuccessor :
    Equiv.Perm (OrientedArcEdge K c) where
  toFun := nextOrientedArcEdge K c
  invFun := previousOrientedArcEdge K c
  left_inv := previous_nextOrientedArcEdge K c
  right_inv := next_previousOrientedArcEdge K c

theorem nextOrientedArcEdge_ne_self (d : OrientedArcEdge K c) :
    nextOrientedArcEdge K c d ≠ d := by
  intro h
  have hedge := congrArg Prod.fst h
  rw [nextOrientedArcEdge_fst] at hedge
  exact otherIncidentEdge_ne_of_mem K c (orientedArcEdgeFinish K c d) d.1
    (orientedArcEdgeFinish_mem_closedCarrier K c d) hedge

/-- A fixed cut vertex used only to choose a starting edge for the cyclic traversal. -/
noncomputable def baseArcVertex : ArcVertex K c :=
  ⟨Classical.choose (arcVertices_nonempty K c),
    Classical.choose_spec (arcVertices_nonempty K c)⟩

/-- A fixed starting orientation for the component-wide cyclic traversal. -/
noncomputable def baseOrientedArcEdge : OrientedArcEdge K c :=
  (leftIncidentEdge K c (baseArcVertex K c), false)

/-- One orbit of the oriented-edge successor permutation. -/
def orientedArcEdgeOrbit (d₀ : OrientedArcEdge K c) : Set (OrientedArcEdge K c) :=
  {d | (orientedArcEdgeSuccessor K c).SameCycle d₀ d}

/-- Underlying unoriented edges occurring in a successor orbit. -/
def arcEdgeOrbit (d₀ : OrientedArcEdge K c) : Set (ArcEdge K c) :=
  Prod.fst '' orientedArcEdgeOrbit K c d₀

theorem mem_orientedArcEdgeOrbit_self (d₀ : OrientedArcEdge K c) :
    d₀ ∈ orientedArcEdgeOrbit K c d₀ :=
  Equiv.Perm.SameCycle.rfl

theorem mem_orientedArcEdgeOrbit_next {d₀ d : OrientedArcEdge K c}
    (hd : d ∈ orientedArcEdgeOrbit K c d₀) :
    nextOrientedArcEdge K c d ∈ orientedArcEdgeOrbit K c d₀ := by
  exact Equiv.Perm.sameCycle_apply_right.mpr hd

theorem mem_orientedArcEdgeOrbit_previous {d₀ d : OrientedArcEdge K c}
    (hd : d ∈ orientedArcEdgeOrbit K c d₀) :
    previousOrientedArcEdge K c d ∈ orientedArcEdgeOrbit K c d₀ := by
  exact Equiv.Perm.sameCycle_symm_apply_right.mpr hd

theorem fst_mem_arcEdgeOrbit {d₀ d : OrientedArcEdge K c}
    (hd : d ∈ orientedArcEdgeOrbit K c d₀) :
    d.1 ∈ arcEdgeOrbit K c d₀ :=
  ⟨d, hd, rfl⟩

theorem arcVertex_eq_orientedStart_or_finish (d : OrientedArcEdge K c)
    (v : ArcVertex K c) (hv : v.1 ∈ arcEdgeClosedCarrier K c d.1) :
    v = orientedArcEdgeStart K c d ∨ v = orientedArcEdgeFinish K c d := by
  have hvEndpoint := arcVertex_eq_arcEdgeLeftEndpoint_or_rightEndpoint K c d.1 v hv
  cases d with
  | mk e b =>
      cases b
      · exact hvEndpoint.imp Subtype.ext Subtype.ext
      · exact hvEndpoint.symm.imp Subtype.ext Subtype.ext

/-- An oriented orbit is closed under taking the other edge at any endpoint of one of its
underlying edges. -/
theorem otherIncidentEdge_mem_arcEdgeOrbit {d₀ : OrientedArcEdge K c}
    {e : ArcEdge K c} (he : e ∈ arcEdgeOrbit K c d₀)
    (v : ArcVertex K c) (hv : v.1 ∈ arcEdgeClosedCarrier K c e) :
    otherIncidentEdge K c v e ∈ arcEdgeOrbit K c d₀ := by
  obtain ⟨d, hd, hde⟩ := he
  have hv' : v.1 ∈ arcEdgeClosedCarrier K c d.1 := hde ▸ hv
  rcases arcVertex_eq_orientedStart_or_finish K c d v hv' with hvStart | hvFinish
  · have hp := mem_orientedArcEdgeOrbit_previous K c hd
    refine ⟨previousOrientedArcEdge K c d, hp, ?_⟩
    rw [previousOrientedArcEdge_fst, ← hvStart, hde]
  · have hn := mem_orientedArcEdgeOrbit_next K c hd
    refine ⟨nextOrientedArcEdge K c d, hn, ?_⟩
    rw [nextOrientedArcEdge_fst, ← hvFinish, hde]

/-- The component carrier swept out by the closed edges in one oriented successor orbit. -/
def arcEdgeOrbitCarrier (d₀ : OrientedArcEdge K c) :
    Set (K.BoundaryComponentType c) :=
  ⋃ e ∈ arcEdgeOrbit K c d₀, arcEdgeClosedCarrier K c e

theorem arcEdgeClosedCarrier_subset_orbitCarrier {d₀ : OrientedArcEdge K c}
    {e : ArcEdge K c} (he : e ∈ arcEdgeOrbit K c d₀) :
    arcEdgeClosedCarrier K c e ⊆ arcEdgeOrbitCarrier K c d₀ := by
  exact subset_iUnion_of_subset e (subset_iUnion_of_subset he Subset.rfl)

theorem arcEdgeOrbit_finite (d₀ : OrientedArcEdge K c) :
    (arcEdgeOrbit K c d₀).Finite :=
  Set.toFinite _

theorem isClosed_arcEdgeOrbitCarrier (d₀ : OrientedArcEdge K c) :
    IsClosed (arcEdgeOrbitCarrier K c d₀) := by
  exact (arcEdgeOrbit_finite K c d₀).isClosed_biUnion fun e _ =>
    isClosed_closure

/-- A smaller vertex chart ball; every point of it lies on the vertex or on one of its two
incident open edges. -/
noncomputable def vertexHalfBallNeighborhood (v : ArcVertex K c) :
    Set (K.BoundaryComponentType c) :=
  (realChartAt K c v.1).source ∩
    (realChartAt K c v.1) ⁻¹'
      Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v / 2)

theorem isOpen_vertexHalfBallNeighborhood (v : ArcVertex K c) :
    IsOpen (vertexHalfBallNeighborhood K c v) :=
  (realChartAt K c v.1).isOpen_inter_preimage Metric.isOpen_ball

theorem vertex_mem_vertexHalfBallNeighborhood (v : ArcVertex K c) :
    v.1 ∈ vertexHalfBallNeighborhood K c v := by
  exact ⟨mem_chart_source ℝ v.1,
    Set.mem_preimage.mpr (Metric.mem_ball_self (half_pos (vertexProbeRadius_pos K c v)))⟩

theorem vertexHalfBallNeighborhood_subset_incidentClosedCarriers
    (v : ArcVertex K c) :
    vertexHalfBallNeighborhood K c v ⊆
      arcEdgeClosedCarrier K c (leftIncidentEdge K c v) ∪
        arcEdgeClosedCarrier K c (rightIncidentEdge K c v) := by
  intro q hq
  have hdist := hq.2
  change (realChartAt K c v.1) q ∈
    Metric.ball ((realChartAt K c v.1) v.1) (vertexProbeRadius K c v / 2) at hdist
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hdist
  rcases lt_trichotomy ((realChartAt K c v.1) q)
      ((realChartAt K c v.1) v.1) with hleft | heq | hright
  · left
    apply subset_closure
    apply leftVertexSide_subset_incidentEdge K c v
    refine ⟨(realChartAt K c v.1) q, ⟨?_, hleft⟩, ?_⟩
    · linarith
    · exact (realChartAt K c v.1).left_inv hq.1
  · have hqv : q = v.1 :=
      (realChartAt K c v.1).injOn hq.1 (mem_chart_source ℝ v.1) heq
    rw [hqv]
    exact Or.inl (vertex_mem_closure_leftIncidentEdge K c v)
  · right
    apply subset_closure
    apply rightVertexSide_subset_incidentEdge K c v
    refine ⟨(realChartAt K c v.1) q, ⟨hright, ?_⟩, ?_⟩
    · linarith
    · exact (realChartAt K c v.1).left_inv hq.1

theorem vertexHalfBallNeighborhood_subset_edge_union_other
    (v : ArcVertex K c) (e : ArcEdge K c)
    (hv : v.1 ∈ arcEdgeClosedCarrier K c e) :
    vertexHalfBallNeighborhood K c v ⊆
      arcEdgeClosedCarrier K c e ∪
        arcEdgeClosedCarrier K c (otherIncidentEdge K c v e) := by
  have hlocal := vertexHalfBallNeighborhood_subset_incidentClosedCarriers K c v
  rw [arcVertex_mem_closedCarrier_iff K c e v] at hv
  rcases hv with rfl | rfl
  · simpa [otherIncidentEdge] using hlocal
  · simpa [otherIncidentEdge,
      (leftIncidentEdge_ne_rightIncidentEdge K c v).symm, union_comm] using hlocal

theorem isOpen_arcEdgeOrbitCarrier (d₀ : OrientedArcEdge K c) :
    IsOpen (arcEdgeOrbitCarrier K c d₀) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨e, heOrbit, hqe⟩ := mem_iUnion₂.mp hq
  rw [arcEdgeClosedCarrier_eq_open_union_endpoints K c e] at hqe
  rcases hqe with hqOpen | hqEndpoint
  · apply Filter.mem_of_superset
      ((isOpen_arcEdgeAmbientCarrier K c e).mem_nhds hqOpen)
    exact (subset_closure.trans
      (arcEdgeClosedCarrier_subset_orbitCarrier K c heOrbit))
  · rcases hqEndpoint with hqLeft | hqRight
    · let v := arcEdgeLeftVertex K c e
      have hqv : q = v.1 := hqLeft
      have hv : v.1 ∈ arcEdgeClosedCarrier K c e :=
        arcEdgeLeftVertex_mem_closedCarrier K c e
      have heOther := otherIncidentEdge_mem_arcEdgeOrbit K c heOrbit v hv
      apply Filter.mem_of_superset
        ((isOpen_vertexHalfBallNeighborhood K c v).mem_nhds
          (hqv ▸ vertex_mem_vertexHalfBallNeighborhood K c v))
      exact (vertexHalfBallNeighborhood_subset_edge_union_other K c v e hv).trans
        (union_subset
          (arcEdgeClosedCarrier_subset_orbitCarrier K c heOrbit)
          (arcEdgeClosedCarrier_subset_orbitCarrier K c heOther))
    · let v := arcEdgeRightVertex K c e
      have hqv : q = v.1 := hqRight
      have hv : v.1 ∈ arcEdgeClosedCarrier K c e :=
        arcEdgeRightVertex_mem_closedCarrier K c e
      have heOther := otherIncidentEdge_mem_arcEdgeOrbit K c heOrbit v hv
      apply Filter.mem_of_superset
        ((isOpen_vertexHalfBallNeighborhood K c v).mem_nhds
          (hqv ▸ vertex_mem_vertexHalfBallNeighborhood K c v))
      exact (vertexHalfBallNeighborhood_subset_edge_union_other K c v e hv).trans
        (union_subset
          (arcEdgeClosedCarrier_subset_orbitCarrier K c heOrbit)
          (arcEdgeClosedCarrier_subset_orbitCarrier K c heOther))

theorem arcEdgeOrbitCarrier_nonempty (d₀ : OrientedArcEdge K c) :
    (arcEdgeOrbitCarrier K c d₀).Nonempty := by
  refine ⟨arcEdgeLeftEndpoint K c d₀.1, ?_⟩
  apply arcEdgeClosedCarrier_subset_orbitCarrier K c
    (fst_mem_arcEdgeOrbit K c (mem_orientedArcEdgeOrbit_self K c d₀))
  exact arcEdgeLeftEndpoint_mem_closure_ambientCarrier K c d₀.1

/-- Connectedness of the boundary component forces one oriented successor orbit to sweep out the
entire component. -/
theorem arcEdgeOrbitCarrier_eq_univ (d₀ : OrientedArcEdge K c) :
    arcEdgeOrbitCarrier K c d₀ = univ :=
  IsClopen.eq_univ
    ⟨isClosed_arcEdgeOrbitCarrier K c d₀,
      isOpen_arcEdgeOrbitCarrier K c d₀⟩
    (arcEdgeOrbitCarrier_nonempty K c d₀)

theorem arcEdge_eq_of_mem_ambientCarriers {e f : ArcEdge K c}
    {q : K.BoundaryComponentType c}
    (hqe : q ∈ arcEdgeAmbientCarrier K c e)
    (hqf : q ∈ arcEdgeAmbientCarrier K c f) : e = f := by
  obtain ⟨q₁, hq₁, hq₁val⟩ := hqe
  obtain ⟨q₂, hq₂, hq₂val⟩ := hqf
  have hq₁q₂ : q₁ = q₂ := Subtype.ext (hq₁val.trans hq₂val.symm)
  have h₁ := connectedComponents_mk_of_mem_arcEdgeCarrier K c e hq₁
  have h₂ := connectedComponents_mk_of_mem_arcEdgeCarrier K c f hq₂
  rw [hq₁q₂] at h₁
  exact h₁.symm.trans h₂

/-- Since the orbit carrier is all of the connected boundary component, every unoriented edge
occurs in that orbit. -/
theorem all_arcEdges_mem_arcEdgeOrbit (d₀ : OrientedArcEdge K c) (e : ArcEdge K c) :
    e ∈ arcEdgeOrbit K c d₀ := by
  let q : K.BoundaryComponentType c := (arcEdgeRepresentative K c e).1
  have hqe : q ∈ arcEdgeAmbientCarrier K c e :=
    ⟨arcEdgeRepresentative K c e, arcEdgeRepresentative_mem_carrier K c e, rfl⟩
  have hqOrbit : q ∈ arcEdgeOrbitCarrier K c d₀ := by
    rw [arcEdgeOrbitCarrier_eq_univ K c d₀]
    exact mem_univ q
  obtain ⟨f, hfOrbit, hqfClosed⟩ := mem_iUnion₂.mp hqOrbit
  rw [arcEdgeClosedCarrier_eq_open_union_endpoints K c f] at hqfClosed
  rcases hqfClosed with hqf | hqEndpoint
  · rwa [arcEdge_eq_of_mem_ambientCarriers K c hqe hqf]
  · have hqNotVertex : q ∉ arcVertices K c := (arcEdgeRepresentative K c e).2
    rcases hqEndpoint with hqLeft | hqRight
    · exact (hqNotVertex (hqLeft.symm ▸ arcEdgeLeftEndpoint_mem_arcVertices K c f)).elim
    · exact (hqNotVertex (hqRight.symm ▸ arcEdgeRightEndpoint_mem_arcVertices K c f)).elim

/-- Orientation reversal as a fixed-point-free involutive permutation. -/
def orientedArcEdgeReversal : Equiv.Perm (OrientedArcEdge K c) where
  toFun := reverseOrientedArcEdge K c
  invFun := reverseOrientedArcEdge K c
  left_inv := reverseOrientedArcEdge_reverseOrientedArcEdge K c
  right_inv := reverseOrientedArcEdge_reverseOrientedArcEdge K c

theorem reverseOrientedArcEdge_ne_self (d : OrientedArcEdge K c) :
    reverseOrientedArcEdge K c d ≠ d := by
  cases d with
  | mk e b => cases b <;> simp [reverseOrientedArcEdge]

theorem reverseOrientedArcEdge_ne_next (d : OrientedArcEdge K c) :
    reverseOrientedArcEdge K c d ≠ nextOrientedArcEdge K c d := by
  intro h
  have hedge := congrArg Prod.fst h
  rw [reverseOrientedArcEdge_fst, nextOrientedArcEdge_fst] at hedge
  exact otherIncidentEdge_ne_of_mem K c (orientedArcEdgeFinish K c d) d.1
    (orientedArcEdgeFinish_mem_closedCarrier K c d) hedge.symm

/-- Reversing after forward continuation is the same as backward continuation after reversing. -/
theorem reverse_nextOrientedArcEdge (d : OrientedArcEdge K c) :
    reverseOrientedArcEdge K c (nextOrientedArcEdge K c d) =
      previousOrientedArcEdge K c (reverseOrientedArcEdge K c d) := by
  apply orientedArcEdge_ext_of_fst_finish (K := K) (c := c)
  · rw [reverseOrientedArcEdge_fst, nextOrientedArcEdge_fst,
      previousOrientedArcEdge_fst, orientedArcEdgeStart_reverse,
      reverseOrientedArcEdge_fst]
  · rw [orientedArcEdgeFinish_reverse, nextOrientedArcEdge_start,
      previousOrientedArcEdge_finish, orientedArcEdgeStart_reverse]

/-- Reversal semiconjugates successor to predecessor. -/
theorem reversal_semiconj_successor :
    SemiconjBy (orientedArcEdgeReversal K c)
      (orientedArcEdgeSuccessor K c) (orientedArcEdgeSuccessor K c)⁻¹ := by
  apply Equiv.ext
  intro d
  change reverseOrientedArcEdge K c (nextOrientedArcEdge K c d) =
    previousOrientedArcEdge K c (reverseOrientedArcEdge K c d)
  exact reverse_nextOrientedArcEdge K c d

theorem reverse_successor_zpow_apply (i : ℤ) (d : OrientedArcEdge K c) :
    reverseOrientedArcEdge K c (((orientedArcEdgeSuccessor K c) ^ i) d) =
      ((orientedArcEdgeSuccessor K c) ^ (-i))
        (reverseOrientedArcEdge K c d) := by
  have h := (reversal_semiconj_successor K c).zpow_right i
  have happ := congrArg (fun p : Equiv.Perm (OrientedArcEdge K c) => p d) h
  change reverseOrientedArcEdge K c (((orientedArcEdgeSuccessor K c) ^ i) d) =
    (((orientedArcEdgeSuccessor K c)⁻¹) ^ i)
      (reverseOrientedArcEdge K c d) at happ
  rwa [inv_zpow'] at happ

/-- No oriented edge and its reversal occur in the same successor cycle. -/
theorem not_sameCycle_reverse (d : OrientedArcEdge K c) :
    ¬ (orientedArcEdgeSuccessor K c).SameCycle d
      (reverseOrientedArcEdge K c d) := by
  rintro ⟨i, hi⟩
  obtain ⟨j, hij | hij⟩ := Int.even_or_odd' i
  · subst i
    have hfixed : reverseOrientedArcEdge K c
        (((orientedArcEdgeSuccessor K c) ^ j) d) =
        ((orientedArcEdgeSuccessor K c) ^ j) d := by
      calc
        reverseOrientedArcEdge K c (((orientedArcEdgeSuccessor K c) ^ j) d) =
            ((orientedArcEdgeSuccessor K c) ^ (-j))
              (reverseOrientedArcEdge K c d) :=
          reverse_successor_zpow_apply K c j d
        _ = ((orientedArcEdgeSuccessor K c) ^ (-j))
              (((orientedArcEdgeSuccessor K c) ^ (2 * j)) d) :=
          congrArg _ hi.symm
        _ = ((orientedArcEdgeSuccessor K c) ^ j) d := by
          have hp : (orientedArcEdgeSuccessor K c) ^ (-j) *
              (orientedArcEdgeSuccessor K c) ^ (2 * j) =
              (orientedArcEdgeSuccessor K c) ^ j := by
            rw [← zpow_add]
            congr 1
            ring
          exact congrArg (fun p : Equiv.Perm (OrientedArcEdge K c) => p d) hp
    exact reverseOrientedArcEdge_ne_self K c _ hfixed
  · subst i
    have hbacktrack : reverseOrientedArcEdge K c
        (((orientedArcEdgeSuccessor K c) ^ j) d) =
        nextOrientedArcEdge K c (((orientedArcEdgeSuccessor K c) ^ j) d) := by
      calc
        reverseOrientedArcEdge K c (((orientedArcEdgeSuccessor K c) ^ j) d) =
            ((orientedArcEdgeSuccessor K c) ^ (-j))
              (reverseOrientedArcEdge K c d) :=
          reverse_successor_zpow_apply K c j d
        _ = ((orientedArcEdgeSuccessor K c) ^ (-j))
              (((orientedArcEdgeSuccessor K c) ^ (2 * j + 1)) d) :=
          congrArg _ hi.symm
        _ = nextOrientedArcEdge K c
              (((orientedArcEdgeSuccessor K c) ^ j) d) := by
          have hp : (orientedArcEdgeSuccessor K c) ^ (-j) *
              (orientedArcEdgeSuccessor K c) ^ (2 * j + 1) =
              (orientedArcEdgeSuccessor K c) *
                (orientedArcEdgeSuccessor K c) ^ j := by
            calc
              _ = (orientedArcEdgeSuccessor K c) ^ (j + 1) := by
                rw [← zpow_add]
                congr 1
                ring
              _ = (orientedArcEdgeSuccessor K c) ^ (1 + j) := by ring_nf
              _ = (orientedArcEdgeSuccessor K c) ^ 1 *
                    (orientedArcEdgeSuccessor K c) ^ j :=
                zpow_add _ 1 j
              _ = _ := by rw [zpow_one]
          rw [← Equiv.Perm.mul_apply, hp]
          rfl
    exact reverseOrientedArcEdge_ne_next K c _ hbacktrack

/-- A point shared by two distinct closed cut edges is one of the finite cut vertices. -/
theorem mem_arcVertices_of_mem_distinct_closedCarriers
    {e f : ArcEdge K c} (hef : e ≠ f)
    {q : K.BoundaryComponentType c}
    (hqe : q ∈ arcEdgeClosedCarrier K c e)
    (hqf : q ∈ arcEdgeClosedCarrier K c f) :
    q ∈ arcVertices K c := by
  by_contra hqVertex
  have hqeOpen : q ∈ arcEdgeAmbientCarrier K c e := by
    rw [arcEdgeClosedCarrier_eq_open_union_endpoints K c e] at hqe
    rcases hqe with hqe | hqe
    · exact hqe
    · rcases hqe with hqLeft | hqRight
      · exact (hqVertex
          (hqLeft.symm ▸ arcEdgeLeftEndpoint_mem_arcVertices K c e)).elim
      · exact (hqVertex
          (hqRight.symm ▸ arcEdgeRightEndpoint_mem_arcVertices K c e)).elim
  have hqfOpen : q ∈ arcEdgeAmbientCarrier K c f := by
    rw [arcEdgeClosedCarrier_eq_open_union_endpoints K c f] at hqf
    rcases hqf with hqf | hqf
    · exact hqf
    · rcases hqf with hqLeft | hqRight
      · exact (hqVertex
          (hqLeft.symm ▸ arcEdgeLeftEndpoint_mem_arcVertices K c f)).elim
      · exact (hqVertex
          (hqRight.symm ▸ arcEdgeRightEndpoint_mem_arcVertices K c f)).elim
  exact hef (arcEdge_eq_of_mem_ambientCarriers K c hqeOpen hqfOpen)

/-- Relative to an oriented edge, every distinct closed edge that meets it is exactly the
predecessor at its start or the successor at its finish. -/
theorem distinct_closedCarrier_intersection_is_predecessor_or_successor
    (d : OrientedArcEdge K c) (f : ArcEdge K c) (hfd : f ≠ d.1)
    {q : K.BoundaryComponentType c}
    (hqd : q ∈ arcEdgeClosedCarrier K c d.1)
    (hqf : q ∈ arcEdgeClosedCarrier K c f) :
    (f = (previousOrientedArcEdge K c d).1 ∧
        q = (orientedArcEdgeStart K c d).1) ∨
      (f = (nextOrientedArcEdge K c d).1 ∧
        q = (orientedArcEdgeFinish K c d).1) := by
  have hqVertex : q ∈ arcVertices K c :=
    mem_arcVertices_of_mem_distinct_closedCarriers K c hfd.symm hqd hqf
  let v : ArcVertex K c := ⟨q, hqVertex⟩
  have hother : f = otherIncidentEdge K c v d.1 :=
    (arcEdge_eq_or_eq_otherIncidentEdge K c v d.1 f hqd hqf).resolve_left hfd
  rcases arcVertex_eq_orientedStart_or_finish K c d v hqd with hv | hv
  · left
    constructor
    · calc
        f = otherIncidentEdge K c v d.1 := hother
        _ = otherIncidentEdge K c (orientedArcEdgeStart K c d) d.1 := by rw [hv]
        _ = (previousOrientedArcEdge K c d).1 :=
          (previousOrientedArcEdge_fst K c d).symm
    · exact congrArg Subtype.val hv
  · right
    constructor
    · calc
        f = otherIncidentEdge K c v d.1 := hother
        _ = otherIncidentEdge K c (orientedArcEdgeFinish K c d) d.1 := by rw [hv]
        _ = (nextOrientedArcEdge K c d).1 :=
          (nextOrientedArcEdge_fst K c d).symm
    · exact congrArg Subtype.val hv

/-- Forgetting orientation is injective on one successor orbit: the two orientations of the
same edge belong to the two distinct successor cycles. -/
theorem fst_injectiveOn_orientedArcEdgeOrbit (d₀ : OrientedArcEdge K c) :
    Set.InjOn Prod.fst (orientedArcEdgeOrbit K c d₀) := by
  intro d₁ hd₁ d₂ hd₂ hedge
  obtain ⟨e₁, b₁⟩ := d₁
  obtain ⟨e₂, b₂⟩ := d₂
  dsimp only at hedge
  subst e₂
  cases b₁ <;> cases b₂
  · rfl
  · exfalso
    apply not_sameCycle_reverse K c (e₁, false)
    exact hd₁.symm.trans hd₂
  · exfalso
    apply not_sameCycle_reverse K c (e₁, true)
    exact hd₁.symm.trans hd₂
  · rfl

/-- The oriented edges in one successor cycle are in canonical bijection with all unoriented
edges of the cut component. -/
noncomputable def orientedArcEdgeOrbitEquivArcEdge (d₀ : OrientedArcEdge K c) :
    orientedArcEdgeOrbit K c d₀ ≃ ArcEdge K c :=
  Equiv.ofBijective
    (fun d : orientedArcEdgeOrbit K c d₀ => d.1.1)
    ⟨by
      intro d₁ d₂ h
      exact Subtype.ext (fst_injectiveOn_orientedArcEdgeOrbit K c d₀ d₁.2 d₂.2 h),
    by
      intro e
      obtain ⟨d, hd, hde⟩ := all_arcEdges_mem_arcEdgeOrbit K c d₀ e
      exact ⟨⟨d, hd⟩, hde⟩⟩

/-- Affine parametrization of a closed cut edge by the unit interval. -/
noncomputable def arcEdgeParamHomeomorph (e : ArcEdge K c) :
    unitInterval ≃ₜ arcEdgeClosedCarrier K c e :=
  smoothStepHomeomorph.trans
    ((iccHomeoI (arcEdgeInf K c e) (arcEdgeSup K c e)
      (arcEdgeInf_lt_arcEdgeSup K c e)).symm.trans
      (arcEdgeClosedHomeomorph K c e))

@[simp]
theorem arcEdgeParamHomeomorph_zero (e : ArcEdge K c) :
    arcEdgeParamHomeomorph K c e 0 =
      ⟨arcEdgeLeftEndpoint K c e,
        arcEdgeLeftEndpoint_mem_closure_ambientCarrier K c e⟩ := by
  change arcEdgeClosedHomeomorph K c e
      ((iccHomeoI (arcEdgeInf K c e) (arcEdgeSup K c e)
        (arcEdgeInf_lt_arcEdgeSup K c e)).symm
          (smoothStepHomeomorph 0)) = _
  rw [smoothStepHomeomorph_zero]
  rw [← arcEdgeClosedHomeomorph_leftEndpoint K c e]
  congr 1
  apply Subtype.ext
  simp

@[simp]
theorem arcEdgeParamHomeomorph_one (e : ArcEdge K c) :
    arcEdgeParamHomeomorph K c e 1 =
      ⟨arcEdgeRightEndpoint K c e,
        arcEdgeRightEndpoint_mem_closure_ambientCarrier K c e⟩ := by
  change arcEdgeClosedHomeomorph K c e
      ((iccHomeoI (arcEdgeInf K c e) (arcEdgeSup K c e)
        (arcEdgeInf_lt_arcEdgeSup K c e)).symm
          (smoothStepHomeomorph 1)) = _
  rw [smoothStepHomeomorph_one]
  rw [← arcEdgeClosedHomeomorph_rightEndpoint K c e]
  congr 1
  apply Subtype.ext
  simp

/-- The injective path that traverses a closed cut edge from its left endpoint to its right
endpoint. -/
noncomputable def arcEdgeForwardPath (e : ArcEdge K c) :
    Path (arcEdgeLeftEndpoint K c e) (arcEdgeRightEndpoint K c e) where
  toFun := (Subtype.val : arcEdgeClosedCarrier K c e →
      K.BoundaryComponentType c) ∘ arcEdgeParamHomeomorph K c e
  continuous_toFun := continuous_subtype_val.comp
    (arcEdgeParamHomeomorph K c e).continuous
  source' := congrArg Subtype.val (arcEdgeParamHomeomorph_zero K c e)
  target' := congrArg Subtype.val (arcEdgeParamHomeomorph_one K c e)

theorem arcEdgeForwardPath_injective (e : ArcEdge K c) :
    Function.Injective (arcEdgeForwardPath K c e) :=
  Subtype.val_injective.comp (arcEdgeParamHomeomorph K c e).injective

theorem range_arcEdgeForwardPath (e : ArcEdge K c) :
    range (arcEdgeForwardPath K c e) = arcEdgeClosedCarrier K c e := by
  apply Subset.antisymm
  · rintro q ⟨t, rfl⟩
    exact (arcEdgeParamHomeomorph K c e t).2
  · intro q hq
    obtain ⟨t, ht⟩ := (arcEdgeParamHomeomorph K c e).surjective ⟨q, hq⟩
    exact ⟨t, congrArg Subtype.val ht⟩

/-- Traverse a cut edge in the direction selected by its orientation bit. -/
noncomputable def orientedArcEdgePath (d : OrientedArcEdge K c) :
    Path (orientedArcEdgeStart K c d).1 (orientedArcEdgeFinish K c d).1 := by
  rcases d with ⟨e, b⟩
  cases b
  · change Path (arcEdgeLeftEndpoint K c e) (arcEdgeRightEndpoint K c e)
    exact arcEdgeForwardPath K c e
  · change Path (arcEdgeRightEndpoint K c e) (arcEdgeLeftEndpoint K c e)
    exact (arcEdgeForwardPath K c e).symm

theorem orientedArcEdgePath_injective (d : OrientedArcEdge K c) :
    Function.Injective (orientedArcEdgePath K c d) := by
  rcases d with ⟨e, b⟩
  cases b
  · change Function.Injective (arcEdgeForwardPath K c e)
    exact arcEdgeForwardPath_injective K c e
  · intro s t hst
    apply unitInterval.symm_bijective.injective
    apply arcEdgeForwardPath_injective K c e
    exact hst

theorem range_orientedArcEdgePath (d : OrientedArcEdge K c) :
    range (orientedArcEdgePath K c d) = arcEdgeClosedCarrier K c d.1 := by
  rcases d with ⟨e, b⟩
  cases b
  · change range (arcEdgeForwardPath K c e) = arcEdgeClosedCarrier K c e
    exact range_arcEdgeForwardPath K c e
  · change range (arcEdgeForwardPath K c e).symm = arcEdgeClosedCarrier K c e
    rw [Path.symm_range]
    exact range_arcEdgeForwardPath K c e

/-- Concatenate a nonempty sequence of paths without inserting a constant initial segment. -/
noncomputable def pathConcatNonempty {Y : Type*} [TopologicalSpace Y] :
    ∀ {n : ℕ} (p : Fin (n + 2) → Y)
      (_F : (i : Fin (n + 1)) → Path (p i.castSucc) (p i.succ)),
      Path (p 0) (p (Fin.last (n + 1)))
  | 0, p, F =>
      (F 0).cast
        (congrArg p (Fin.ext rfl))
        (congrArg p (Fin.ext rfl))
  | n + 1, p, F => by
      let initialPath := pathConcatNonempty (p ∘ Fin.castSucc)
        (fun i ↦ F i.castSucc)
      let joined := initialPath.trans (F (Fin.last (n + 1)))
      exact joined.cast
        (congrArg p (Fin.ext rfl))
        (congrArg p (Fin.ext rfl))

@[simp]
theorem pathConcatNonempty_zero {Y : Type*} [TopologicalSpace Y]
    (p : Fin 2 → Y) (F : (i : Fin 1) → Path (p i.castSucc) (p i.succ)) :
    pathConcatNonempty p F =
      (F 0).cast (congrArg p (Fin.ext rfl)) (congrArg p (Fin.ext rfl)) :=
  rfl

theorem pathConcatNonempty_succ {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (p : Fin (n + 3) → Y)
    (F : (i : Fin (n + 2)) → Path (p i.castSucc) (p i.succ)) :
    pathConcatNonempty p F =
      ((pathConcatNonempty (p ∘ Fin.castSucc) (fun i ↦ F i.castSucc)).trans
        (F (Fin.last (n + 1)))).cast
          (congrArg p (Fin.ext rfl)) (congrArg p (Fin.ext rfl)) :=
  rfl

theorem range_pathConcatNonempty {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (p : Fin (n + 2) → Y)
    (F : (i : Fin (n + 1)) → Path (p i.castSucc) (p i.succ)) :
    range (pathConcatNonempty p F) = ⋃ i, range (F i) := by
  induction n with
  | zero =>
      change range (F 0) = ⋃ i, range (F i)
      ext y
      simp only [mem_iUnion]
      constructor
      · exact fun hy ↦ ⟨0, hy⟩
      · rintro ⟨i, hi⟩
        have hi0 : i = 0 := Fin.eq_zero i
        subst i
        exact hi
  | succ n ih =>
      change range ((pathConcatNonempty (p ∘ Fin.castSucc)
        (fun i ↦ F i.castSucc)).trans (F (Fin.last (n + 1)))) = _
      rw [Path.trans_range, ih]
      ext y
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro (hy | hy)
        · obtain ⟨i, hi⟩ := hy
          exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last (n + 1), hy⟩
      · rintro ⟨i, hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩

/-- Version of `pathConcatNonempty` indexed directly by its positive number of segments. -/
noncomputable def pathConcatPositive {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (hn : 0 < n) (p : Fin (n + 1) → Y)
    (F : (i : Fin n) → Path (p i.castSucc) (p i.succ)) :
    Path (p 0) (p (Fin.last n)) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => exact pathConcatNonempty p F

theorem range_pathConcatPositive {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (hn : 0 < n) (p : Fin (n + 1) → Y)
    (F : (i : Fin n) → Path (p i.castSucc) (p i.succ)) :
    range (pathConcatPositive hn p F) = ⋃ i, range (F i) := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => exact range_pathConcatNonempty p F

/-- Two injective paths whose ranges meet only at their shared endpoint have injective
concatenation. -/
theorem pathTrans_injective_of_inter_subset_singleton
    {Y : Type*} [TopologicalSpace Y] {a b d : Y}
    (f : Path a b) (g : Path b d)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hinter : range f ∩ range g ⊆ {b}) :
    Function.Injective (f.trans g) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht
  · apply Subtype.ext
    have harg := congrArg Subtype.val (hf hst)
    dsimp only at harg
    linarith
  · have hmeet : f ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨s.2.1, hs⟩⟩ = b := by
      apply hinter
      constructor
      · exact mem_range_self _
      · exact ⟨⟨2 * t - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 ht).le, t.2.2⟩⟩, hst.symm⟩
    have hleft : (⟨2 * s,
        (unitInterval.mul_pos_mem_iff zero_lt_two).2
          ⟨s.2.1, hs⟩⟩ : unitInterval) = 1 := by
      apply hf
      exact hmeet.trans f.target.symm
    have hright : (⟨2 * t - 1,
        unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.1 ht).le, t.2.2⟩⟩ : unitInterval) = 0 := by
      apply hg
      exact (hst.symm.trans hmeet).trans g.source.symm
    have hleftVal := congrArg Subtype.val hleft
    have hrightVal := congrArg Subtype.val hright
    dsimp only at hleftVal hrightVal
    norm_num at hleftVal hrightVal
    exfalso
    linarith
  · have ht : (t : ℝ) ≤ 1 / 2 := by assumption
    have hmeet : f ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨t.2.1, ht⟩⟩ = b := by
      apply hinter
      constructor
      · exact mem_range_self _
      · exact ⟨⟨2 * s - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 hs).le, s.2.2⟩⟩, hst⟩
    have hleft : (⟨2 * t,
        (unitInterval.mul_pos_mem_iff zero_lt_two).2
          ⟨t.2.1, ht⟩⟩ : unitInterval) = 1 := by
      apply hf
      exact hmeet.trans f.target.symm
    have hright : (⟨2 * s - 1,
        unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.1 hs).le, s.2.2⟩⟩ : unitInterval) = 0 := by
      apply hg
      exact (hst.trans hmeet).trans g.source.symm
    have hleftVal := congrArg Subtype.val hleft
    have hrightVal := congrArg Subtype.val hright
    dsimp only at hleftVal hrightVal
    norm_num at hleftVal hrightVal
    exfalso
    linarith
  · apply Subtype.ext
    have harg := congrArg Subtype.val (hg hst)
    dsimp only at harg
    linarith

/-- A linearly ordered nonempty chain of injective path segments has injective concatenation
when every earlier/later pair meets only at the later segment's starting vertex. -/
theorem pathConcatNonempty_injective
    {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (p : Fin (n + 2) → Y)
    (F : (i : Fin (n + 1)) → Path (p i.castSucc) (p i.succ))
    (hF : ∀ i, Function.Injective (F i))
    (hinter : ∀ (i j : Fin (n + 1)), i.val < j.val →
      range (F i) ∩ range (F j) ⊆ {p j.castSucc}) :
    Function.Injective (pathConcatNonempty p F) := by
  induction n with
  | zero =>
      change Function.Injective (F 0)
      exact hF 0
  | succ n ih =>
      change Function.Injective
        ((pathConcatNonempty (p ∘ Fin.castSucc)
          (fun i ↦ F i.castSucc)).trans (F (Fin.last (n + 1))))
      apply pathTrans_injective_of_inter_subset_singleton
      · apply ih
        · exact fun i ↦ hF i.castSucc
        · intro i j hij
          exact hinter i.castSucc j.castSucc hij
      · exact hF (Fin.last (n + 1))
      · intro q hq
        rw [range_pathConcatNonempty] at hq
        simp only [mem_inter_iff, mem_iUnion] at hq
        obtain ⟨i, hi⟩ := hq.1
        have hilast : (i.castSucc : Fin (n + 2)).val <
            (Fin.last (n + 1)).val := by
          simpa only [Fin.val_castSucc, Fin.val_last] using i.isLt
        apply hinter i.castSucc (Fin.last (n + 1)) hilast
        exact ⟨hi, hq.2⟩

/-- Closing an injective arc by a second injective arc is injective away from the final endpoint
when the two ranges meet only at their common start and finish. -/
theorem pathTrans_injOn_lt_one_of_inter_subset_endpoints
    {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (f : Path a b) (g : Path b a)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hinter : range f ∩ range g ⊆ {b, a}) :
    Set.InjOn (f.trans g) {t : unitInterval | (t : ℝ) < 1} := by
  intro s hsMem t htMem hst
  change (s : ℝ) < 1 at hsMem
  change (t : ℝ) < 1 at htMem
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht
  · apply Subtype.ext
    have harg := congrArg Subtype.val (hf hst)
    dsimp only at harg
    linarith
  · have hmeet : f ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨s.2.1, hs⟩⟩ ∈ ({b, a} : Set Y) := by
      apply hinter
      exact ⟨mem_range_self _, ⟨⟨2 * t - 1,
        unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.1 ht).le, t.2.2⟩⟩, hst.symm⟩⟩
    rcases hmeet with hmeet | hmeet
    · have hleft : (⟨2 * s,
          (unitInterval.mul_pos_mem_iff zero_lt_two).2
            ⟨s.2.1, hs⟩⟩ : unitInterval) = 1 := by
        apply hf
        exact hmeet.trans f.target.symm
      have hright : (⟨2 * t - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 ht).le, t.2.2⟩⟩ : unitInterval) = 0 := by
        apply hg
        exact (hst.symm.trans hmeet).trans g.source.symm
      have hleftVal := congrArg Subtype.val hleft
      have hrightVal := congrArg Subtype.val hright
      dsimp only at hleftVal hrightVal
      norm_num at hleftVal hrightVal
      exfalso
      linarith
    · have hleft : (⟨2 * s,
          (unitInterval.mul_pos_mem_iff zero_lt_two).2
            ⟨s.2.1, hs⟩⟩ : unitInterval) = 0 := by
        apply hf
        exact hmeet.trans f.source.symm
      have hright : (⟨2 * t - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 ht).le, t.2.2⟩⟩ : unitInterval) = 1 := by
        apply hg
        exact (hst.symm.trans hmeet).trans g.target.symm
      have hrightVal := congrArg Subtype.val hright
      dsimp only at hrightVal
      norm_num at hrightVal
      exfalso
      linarith
  · have ht : (t : ℝ) ≤ 1 / 2 := by assumption
    have hmeet : f ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨t.2.1, ht⟩⟩ ∈ ({b, a} : Set Y) := by
      apply hinter
      exact ⟨mem_range_self _, ⟨⟨2 * s - 1,
        unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.1 hs).le, s.2.2⟩⟩, hst⟩⟩
    rcases hmeet with hmeet | hmeet
    · have hleft : (⟨2 * t,
          (unitInterval.mul_pos_mem_iff zero_lt_two).2
            ⟨t.2.1, ht⟩⟩ : unitInterval) = 1 := by
        apply hf
        exact hmeet.trans f.target.symm
      have hright : (⟨2 * s - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 hs).le, s.2.2⟩⟩ : unitInterval) = 0 := by
        apply hg
        exact (hst.trans hmeet).trans g.source.symm
      have hleftVal := congrArg Subtype.val hleft
      have hrightVal := congrArg Subtype.val hright
      dsimp only at hleftVal hrightVal
      norm_num at hleftVal hrightVal
      exfalso
      linarith
    · have hleft : (⟨2 * t,
          (unitInterval.mul_pos_mem_iff zero_lt_two).2
            ⟨t.2.1, ht⟩⟩ : unitInterval) = 0 := by
        apply hf
        exact hmeet.trans f.source.symm
      have hright : (⟨2 * s - 1,
          unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 hs).le, s.2.2⟩⟩ : unitInterval) = 1 := by
        apply hg
        exact (hst.trans hmeet).trans g.target.symm
      have hrightVal := congrArg Subtype.val hright
      dsimp only at hrightVal
      norm_num at hrightVal
      exfalso
      linarith
  · apply Subtype.ext
    have harg := congrArg Subtype.val (hg hst)
    dsimp only at harg
    linarith

theorem pathTrans_injOn_lt_one_of_inter_subset_endpoints_of_target_eq
    {Y : Type*} [TopologicalSpace Y] {a b d : Y}
    (f : Path a b) (g : Path b d) (hda : d = a)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hinter : range f ∩ range g ⊆ {b, a}) :
    Set.InjOn (f.trans g) {t : unitInterval | (t : ℝ) < 1} := by
  subst d
  exact pathTrans_injOn_lt_one_of_inter_subset_endpoints f g hf hg hinter

/-- A cyclically closed nonempty chain is injective on the half-open parameter interval when
nonconsecutive segments are disjoint and only the first/last pair meets at the closing vertex. -/
theorem pathConcatNonempty_injOn_cycle
    {Y : Type*} [TopologicalSpace Y] {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 2) → Y)
    (F : (i : Fin (n + 1)) → Path (p i.castSucc) (p i.succ))
    (hclose : p (Fin.last (n + 1)) = p 0)
    (hF : ∀ i, Function.Injective (F i))
    (hinter : ∀ (i j : Fin (n + 1)), i.val < j.val →
      range (F i) ∩ range (F j) ⊆
        if i = 0 ∧ j = Fin.last n then {p j.castSucc, p 0}
        else {p j.castSucc}) :
    Set.InjOn (pathConcatNonempty p F)
      {t : unitInterval | (t : ℝ) < 1} := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
      change Set.InjOn
        ((pathConcatNonempty (p ∘ Fin.castSucc)
          (fun i ↦ F i.castSucc)).trans (F (Fin.last (n + 1)))) _
      apply pathTrans_injOn_lt_one_of_inter_subset_endpoints_of_target_eq
      · exact hclose
      · apply pathConcatNonempty_injective
        · exact fun i ↦ hF i.castSucc
        · intro i j hij
          have hpair := hinter i.castSucc j.castSucc hij
          rw [if_neg] at hpair
          · exact hpair
          · rintro ⟨_, hjlast⟩
            have hval := congrArg Fin.val hjlast
            simp only [Fin.val_castSucc, Fin.val_last] at hval
            omega
      · exact hF (Fin.last (n + 1))
      · intro q hq
        rw [range_pathConcatNonempty] at hq
        simp only [mem_inter_iff, mem_iUnion] at hq
        obtain ⟨i, hi⟩ := hq.1
        have hilast : (i.castSucc : Fin (n + 2)).val <
            (Fin.last (n + 1)).val := by
          simpa only [Fin.val_castSucc, Fin.val_last] using i.isLt
        have hpair := hinter i.castSucc (Fin.last (n + 1)) hilast
        by_cases hiZero : i = 0
        · rw [if_pos] at hpair
          · exact hpair ⟨hi, hq.2⟩
          · constructor
            · rw [hiZero]
              apply Fin.ext
              rfl
            · rfl
        · rw [if_neg] at hpair
          · exact Or.inl (hpair ⟨hi, hq.2⟩)
          · rintro ⟨hiCast, _⟩
            apply hiZero
            apply Fin.ext
            have hval := congrArg Fin.val hiCast
            simpa only [Fin.val_castSucc, Fin.val_zero] using hval

/-- The cyclic concatenation theorem indexed by its total (at least two) number of segments. -/
theorem pathConcatPositive_injOn_cycle
    {Y : Type*} [TopologicalSpace Y] {n : ℕ} (hn : 2 ≤ n)
    (p : Fin (n + 1) → Y)
    (F : (i : Fin n) → Path (p i.castSucc) (p i.succ))
    (hclose : p (Fin.last n) = p 0)
    (hF : ∀ i, Function.Injective (F i))
    (hinter : ∀ (i j : Fin n), i.val < j.val →
      range (F i) ∩ range (F j) ⊆
        if i.val = 0 ∧ j.val + 1 = n then {p j.castSucc, p 0}
        else {p j.castSucc}) :
    Set.InjOn (pathConcatPositive (zero_lt_two.trans_le hn) p F)
      {t : unitInterval | (t : ℝ) < 1} := by
  cases n with
  | zero => omega
  | succ n =>
      change Set.InjOn (pathConcatNonempty p F) _
      apply pathConcatNonempty_injOn_cycle (by omega) p F hclose hF
      intro i j hij
      have hpair := hinter i j hij
      have hspecial :
          (i = 0 ∧ j = Fin.last n) ↔
            (i.val = 0 ∧ j.val + 1 = n + 1) := by
        constructor
        · rintro ⟨rfl, rfl⟩
          simp
        · rintro ⟨hi, hj⟩
          constructor
          · apply Fin.ext
            exact hi
          · apply Fin.ext
            simp only [Fin.val_last]
            omega
      by_cases hs : i = 0 ∧ j = Fin.last n
      · rw [if_pos hs]
        rw [if_pos (hspecial.mp hs)] at hpair
        exact hpair
      · rw [if_neg hs]
        rw [if_neg (fun h ↦ hs (hspecial.mpr h))] at hpair
        exact hpair

/-- The range of a nonempty finite concatenation is the union of the ranges of its segments. -/
theorem range_pathConcat_succ {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (p : Fin (n + 2) → Y)
    (F : (i : Fin (n + 1)) → Path (p i.castSucc) (p i.succ)) :
    range (Path.concat p F) = ⋃ i, range (F i) := by
  induction n with
  | zero =>
      calc
        range (Path.concat p F) =
            range ((Path.concat (p ∘ Fin.castSucc)
              (fun i ↦ F i.castSucc)).trans (F (Fin.last 0))) :=
          congrArg (fun γ : Path (p 0) (p (Fin.last 1)) ↦
              Set.range (γ : unitInterval → Y))
            (Path.concat_succ p F)
        _ = range (Path.concat (p ∘ Fin.castSucc)
              (fun i ↦ F i.castSucc)) ∪ range (F (Fin.last 0)) :=
          Path.trans_range _ _
        _ = {(p ∘ Fin.castSucc) 0} ∪ range (F (Fin.last 0)) := by
          rw [Path.concat_zero, Path.refl_range]
        _ = ⋃ i, range (F i) := by
          ext y
          simp only [mem_union, mem_singleton_iff, mem_iUnion]
          constructor
          · rintro (rfl | hy)
            · refine ⟨Fin.last 0, ?_⟩
              convert Path.source_mem_range (F (Fin.last 0)) using 1
              apply congrArg p
              apply Fin.ext
              rfl
            · exact ⟨Fin.last 0, hy⟩
          · rintro ⟨i, hi⟩
            have hi0 : i = Fin.last 0 := Fin.eq_zero i
            subst i
            exact Or.inr hi
  | succ n ih =>
      calc
        range (Path.concat p F) =
            range ((Path.concat (p ∘ Fin.castSucc)
              (fun i ↦ F i.castSucc)).trans (F (Fin.last (n + 1)))) :=
          congrArg (fun γ : Path (p 0) (p (Fin.last (n + 2))) ↦
              Set.range (γ : unitInterval → Y))
            (Path.concat_succ p F)
        _ = range (Path.concat (p ∘ Fin.castSucc)
              (fun i ↦ F i.castSucc)) ∪ range (F (Fin.last (n + 1))) :=
          Path.trans_range _ _
        _ = (⋃ i : Fin (n + 1), range (F i.castSucc)) ∪
              range (F (Fin.last (n + 1))) := by
          rw [ih]
        _ = ⋃ i, range (F i) := by
          ext y
          simp only [mem_union, mem_iUnion]
          constructor
          · rintro (hy | hy)
            · obtain ⟨i, hi⟩ := hy
              exact ⟨i.castSucc, hi⟩
            · exact ⟨Fin.last (n + 1), hy⟩
          · rintro ⟨i, hi⟩
            cases i using Fin.lastCases with
            | last => exact Or.inr hi
            | cast i => exact Or.inl ⟨i, hi⟩

theorem range_pathConcat_of_pos {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (hn : 0 < n) (p : Fin (n + 1) → Y)
    (F : (i : Fin n) → Path (p i.castSucc) (p i.succ)) :
    range (Path.concat p F) = ⋃ i, range (F i) := by
  cases n with
  | zero => exact (Nat.lt_asymm hn hn).elim
  | succ n => exact range_pathConcat_succ p F

/-- Number of edges in the successor cycle based at `d₀`. -/
noncomputable def orientedArcEdgeCycleLength (d₀ : OrientedArcEdge K c) : ℕ :=
  (orientedArcEdgeSuccessor K c).toList d₀ |>.length

theorem two_le_orientedArcEdgeCycleLength (d₀ : OrientedArcEdge K c) :
    2 ≤ orientedArcEdgeCycleLength K c d₀ := by
  rw [orientedArcEdgeCycleLength,
    Equiv.Perm.two_le_length_toList_iff_mem_support]
  exact Equiv.Perm.mem_support.mpr (nextOrientedArcEdge_ne_self K c d₀)

theorem orientedArcEdgeCycleLength_pos (d₀ : OrientedArcEdge K c) :
    0 < orientedArcEdgeCycleLength K c d₀ :=
  zero_lt_two.trans_le (two_le_orientedArcEdgeCycleLength K c d₀)

theorem successor_pow_cycleLength_apply (d₀ : OrientedArcEdge K c) :
    ((orientedArcEdgeSuccessor K c) ^
      (orientedArcEdgeCycleLength K c d₀)) d₀ = d₀ := by
  let p := orientedArcEdgeSuccessor K c
  have hperiod := Equiv.Perm.pow_mod_card_support_cycleOf_self_apply p
    (orientedArcEdgeCycleLength K c d₀) d₀
  have hlen : orientedArcEdgeCycleLength K c d₀ =
      (p.cycleOf d₀).support.card := by
    exact Equiv.Perm.length_toList p d₀
  rw [hlen] at hperiod ⊢
  simpa using hperiod.symm

/-- The oriented edge at a bounded index in the successor cycle. -/
noncomputable def orientedArcEdgeCycleEdge (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) : OrientedArcEdge K c :=
  ((orientedArcEdgeSuccessor K c) ^ i.val) d₀

theorem orientedArcEdgeCycleEdge_mem_orbit (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    orientedArcEdgeCycleEdge K c d₀ i ∈ orientedArcEdgeOrbit K c d₀ := by
  exact ⟨i.val, rfl⟩

theorem orientedArcEdgeCycleEdge_injective (d₀ : OrientedArcEdge K c) :
    Function.Injective (orientedArcEdgeCycleEdge K c d₀) := by
  intro i j hij
  apply Fin.ext
  have hlen : orientedArcEdgeCycleLength K c d₀ =
      ((orientedArcEdgeSuccessor K c).toList d₀).length := rfl
  have hi : i.val < ((orientedArcEdgeSuccessor K c).toList d₀).length := by
    simpa only [← hlen] using i.isLt
  have hj : j.val < ((orientedArcEdgeSuccessor K c).toList d₀).length := by
    simpa only [← hlen] using j.isLt
  apply (Equiv.Perm.nodup_toList
    (orientedArcEdgeSuccessor K c) d₀).getElem_inj_iff.mp
  rw [Equiv.Perm.getElem_toList _ _ i.val hi,
    Equiv.Perm.getElem_toList _ _ j.val hj]
  exact hij

theorem orientedArcEdgeCycleEdge_fst_injective (d₀ : OrientedArcEdge K c) :
    Function.Injective (fun i : Fin (orientedArcEdgeCycleLength K c d₀) ↦
      (orientedArcEdgeCycleEdge K c d₀ i).1) := by
  intro i j hij
  apply orientedArcEdgeCycleEdge_injective K c d₀
  exact fst_injectiveOn_orientedArcEdgeOrbit K c d₀
    (orientedArcEdgeCycleEdge_mem_orbit K c d₀ i)
    (orientedArcEdgeCycleEdge_mem_orbit K c d₀ j) hij

theorem orientedArcEdgeCycleEdge_fst_surjective (d₀ : OrientedArcEdge K c) :
    Function.Surjective (fun i : Fin (orientedArcEdgeCycleLength K c d₀) ↦
      (orientedArcEdgeCycleEdge K c d₀ i).1) := by
  intro e
  obtain ⟨d, hdOrbit, hde⟩ := all_arcEdges_mem_arcEdgeOrbit K c d₀ e
  have hdSupport : d₀ ∈ (orientedArcEdgeSuccessor K c).support :=
    Equiv.Perm.mem_support.mpr (nextOrientedArcEdge_ne_self K c d₀)
  have hdList : d ∈ (orientedArcEdgeSuccessor K c).toList d₀ :=
    Equiv.Perm.mem_toList_iff.mpr ⟨hdOrbit, hdSupport⟩
  obtain ⟨i, hi, hid⟩ := List.getElem_of_mem hdList
  let j : Fin (orientedArcEdgeCycleLength K c d₀) := ⟨i, hi⟩
  refine ⟨j, ?_⟩
  change (((orientedArcEdgeSuccessor K c) ^ i) d₀).1 = e
  rw [← Equiv.Perm.getElem_toList (orientedArcEdgeSuccessor K c) d₀ i hi,
    hid, hde]

/-- Bounded successor indices enumerate the unoriented cut edges exactly once. -/
noncomputable def orientedArcEdgeCycleEdgeEquiv (d₀ : OrientedArcEdge K c) :
    Fin (orientedArcEdgeCycleLength K c d₀) ≃ ArcEdge K c :=
  Equiv.ofBijective
    (fun i ↦ (orientedArcEdgeCycleEdge K c d₀ i).1)
    ⟨orientedArcEdgeCycleEdge_fst_injective K c d₀,
      orientedArcEdgeCycleEdge_fst_surjective K c d₀⟩

/-- Cyclic successor of a bounded edge index. -/
noncomputable def orientedArcEdgeCycleIndexNext (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    Fin (orientedArcEdgeCycleLength K c d₀) := by
  by_cases h : i.val + 1 < orientedArcEdgeCycleLength K c d₀
  · exact ⟨i.val + 1, h⟩
  · exact ⟨0, orientedArcEdgeCycleLength_pos K c d₀⟩

/-- Cyclic predecessor of a bounded edge index. -/
noncomputable def orientedArcEdgeCycleIndexPrevious (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    Fin (orientedArcEdgeCycleLength K c d₀) := by
  by_cases h : 0 < i.val
  · exact ⟨i.val - 1, by omega⟩
  · exact ⟨orientedArcEdgeCycleLength K c d₀ - 1,
      Nat.sub_lt (orientedArcEdgeCycleLength_pos K c d₀) zero_lt_one⟩

theorem orientedArcEdgeCycleEdge_indexNext (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    orientedArcEdgeCycleEdge K c d₀
        (orientedArcEdgeCycleIndexNext K c d₀ i) =
      nextOrientedArcEdge K c (orientedArcEdgeCycleEdge K c d₀ i) := by
  rw [orientedArcEdgeCycleIndexNext]
  split_ifs with h
  · change ((orientedArcEdgeSuccessor K c) ^ (i.val + 1)) d₀ = _
    rw [pow_succ', Equiv.Perm.mul_apply]
    rfl
  · have hiLast : i.val + 1 = orientedArcEdgeCycleLength K c d₀ := by
      omega
    change ((orientedArcEdgeSuccessor K c) ^ 0) d₀ =
      nextOrientedArcEdge K c
        (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)
    rw [pow_zero, Equiv.Perm.one_apply]
    calc
      d₀ = ((orientedArcEdgeSuccessor K c) ^
          (orientedArcEdgeCycleLength K c d₀)) d₀ :=
        (successor_pow_cycleLength_apply K c d₀).symm
      _ = ((orientedArcEdgeSuccessor K c) ^ (i.val + 1)) d₀ := by
        rw [hiLast]
      _ = nextOrientedArcEdge K c
          (((orientedArcEdgeSuccessor K c) ^ i.val) d₀) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl

theorem orientedArcEdgeCycleEdge_indexPrevious (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    orientedArcEdgeCycleEdge K c d₀
        (orientedArcEdgeCycleIndexPrevious K c d₀ i) =
      previousOrientedArcEdge K c (orientedArcEdgeCycleEdge K c d₀ i) := by
  have hpos := orientedArcEdgeCycleLength_pos K c d₀
  rw [orientedArcEdgeCycleIndexPrevious]
  split_ifs with hi
  · apply (orientedArcEdgeSuccessor K c).injective
    change nextOrientedArcEdge K c
        (((orientedArcEdgeSuccessor K c) ^ (i.val - 1)) d₀) =
      nextOrientedArcEdge K c
        (previousOrientedArcEdge K c
          (((orientedArcEdgeSuccessor K c) ^ i.val) d₀))
    rw [next_previousOrientedArcEdge]
    calc
      nextOrientedArcEdge K c
          (((orientedArcEdgeSuccessor K c) ^ (i.val - 1)) d₀) =
          ((orientedArcEdgeSuccessor K c) ^ ((i.val - 1) + 1)) d₀ := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
      _ = ((orientedArcEdgeSuccessor K c) ^ i.val) d₀ := by
        rw [Nat.sub_add_cancel (by omega)]
  · have hiZero : i.val = 0 := by omega
    apply (orientedArcEdgeSuccessor K c).injective
    change nextOrientedArcEdge K c
        (((orientedArcEdgeSuccessor K c) ^
          (orientedArcEdgeCycleLength K c d₀ - 1)) d₀) =
      nextOrientedArcEdge K c
        (previousOrientedArcEdge K c
          (((orientedArcEdgeSuccessor K c) ^ i.val) d₀))
    rw [next_previousOrientedArcEdge]
    rw [hiZero, pow_zero, Equiv.Perm.one_apply]
    calc
      nextOrientedArcEdge K c
          (((orientedArcEdgeSuccessor K c) ^
            (orientedArcEdgeCycleLength K c d₀ - 1)) d₀) =
          ((orientedArcEdgeSuccessor K c) ^
            ((orientedArcEdgeCycleLength K c d₀ - 1) + 1)) d₀ := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
      _ = ((orientedArcEdgeSuccessor K c) ^
          (orientedArcEdgeCycleLength K c d₀)) d₀ := by
        rw [Nat.sub_add_cancel hpos]
      _ = d₀ := successor_pow_cycleLength_apply K c d₀

/-- Exact predecessor/successor incidence for two distinct edges in the bounded cyclic
enumeration. -/
theorem cycleEdge_intersection_is_indexPrevious_or_indexNext
    (d₀ : OrientedArcEdge K c)
    {i j : Fin (orientedArcEdgeCycleLength K c d₀)} (hij : i ≠ j)
    {q : K.BoundaryComponentType c}
    (hqi : q ∈ arcEdgeClosedCarrier K c
      (orientedArcEdgeCycleEdge K c d₀ i).1)
    (hqj : q ∈ arcEdgeClosedCarrier K c
      (orientedArcEdgeCycleEdge K c d₀ j).1) :
    (j = orientedArcEdgeCycleIndexPrevious K c d₀ i ∧
        q = (orientedArcEdgeStart K c
          (orientedArcEdgeCycleEdge K c d₀ i)).1) ∨
      (j = orientedArcEdgeCycleIndexNext K c d₀ i ∧
        q = (orientedArcEdgeFinish K c
          (orientedArcEdgeCycleEdge K c d₀ i)).1) := by
  have hedge : (orientedArcEdgeCycleEdge K c d₀ j).1 ≠
      (orientedArcEdgeCycleEdge K c d₀ i).1 := by
    intro h
    exact hij (orientedArcEdgeCycleEdge_fst_injective K c d₀ h.symm)
  rcases distinct_closedCarrier_intersection_is_predecessor_or_successor K c
      (orientedArcEdgeCycleEdge K c d₀ i)
      (orientedArcEdgeCycleEdge K c d₀ j).1 hedge hqi hqj with hprev | hnext
  · left
    refine ⟨?_, hprev.2⟩
    apply orientedArcEdgeCycleEdge_fst_injective K c d₀
    change (orientedArcEdgeCycleEdge K c d₀ j).1 =
      (orientedArcEdgeCycleEdge K c d₀
        (orientedArcEdgeCycleIndexPrevious K c d₀ i)).1
    exact hprev.1.trans (congrArg Prod.fst
      (orientedArcEdgeCycleEdge_indexPrevious K c d₀ i).symm)
  · right
    refine ⟨?_, hnext.2⟩
    apply orientedArcEdgeCycleEdge_fst_injective K c d₀
    change (orientedArcEdgeCycleEdge K c d₀ j).1 =
      (orientedArcEdgeCycleEdge K c d₀
        (orientedArcEdgeCycleIndexNext K c d₀ i)).1
    exact hnext.1.trans (congrArg Prod.fst
      (orientedArcEdgeCycleEdge_indexNext K c d₀ i).symm)

/-- In the linear order obtained by cutting the cycle at index zero, distinct edge closures
meet only for consecutive indices, except for the first/last closing vertex. -/
theorem cycleEdge_intersection_of_lt (d₀ : OrientedArcEdge K c)
    {i j : Fin (orientedArcEdgeCycleLength K c d₀)} (hij : i.val < j.val)
    {q : K.BoundaryComponentType c}
    (hqi : q ∈ arcEdgeClosedCarrier K c
      (orientedArcEdgeCycleEdge K c d₀ i).1)
    (hqj : q ∈ arcEdgeClosedCarrier K c
      (orientedArcEdgeCycleEdge K c d₀ j).1) :
    (j.val = i.val + 1 ∧
        q = (orientedArcEdgeFinish K c
          (orientedArcEdgeCycleEdge K c d₀ i)).1) ∨
      (i.val = 0 ∧
        j.val + 1 = orientedArcEdgeCycleLength K c d₀ ∧
        q = (orientedArcEdgeStart K c
          (orientedArcEdgeCycleEdge K c d₀ i)).1) := by
  have hine : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    omega
  rcases cycleEdge_intersection_is_indexPrevious_or_indexNext K c d₀ hine hqi hqj with
      hprev | hnext
  · right
    have hpos := orientedArcEdgeCycleLength_pos K c d₀
    rw [orientedArcEdgeCycleIndexPrevious] at hprev
    split_ifs at hprev with hi
    · have hval := congrArg Fin.val hprev.1
      dsimp only at hval
      omega
    · have hval := congrArg Fin.val hprev.1
      dsimp only at hval
      exact ⟨by omega, by omega, hprev.2⟩
  · left
    rw [orientedArcEdgeCycleIndexNext] at hnext
    split_ifs at hnext with hi
    · have hval := congrArg Fin.val hnext.1
      dsimp only at hval
      exact ⟨hval, hnext.2⟩
    · have hval := congrArg Fin.val hnext.1
      dsimp only at hval
      omega

/-- The `i`th vertex in the lifted cyclic traversal, retaining the duplicated final vertex. -/
noncomputable def orientedArcEdgeCycleVertex (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀ + 1)) :
    K.BoundaryComponentType c :=
  (orientedArcEdgeStart K c
    (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)).1

theorem orientedArcEdgeCycleVertex_succ_eq_finish (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    orientedArcEdgeCycleVertex K c d₀ i.succ =
      (orientedArcEdgeFinish K c
        (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)).1 := by
  have hpow :
      ((orientedArcEdgeSuccessor K c) ^ (i.val + 1)) d₀ =
        nextOrientedArcEdge K c
          (((orientedArcEdgeSuccessor K c) ^ i.val) d₀) := by
    rw [pow_succ', Equiv.Perm.mul_apply]
    rfl
  change (orientedArcEdgeStart K c
    (((orientedArcEdgeSuccessor K c) ^ (i.val + 1)) d₀)).1 = _
  rw [hpow, nextOrientedArcEdge_start]

/-- The `i`th parametrized edge, cast to the corresponding consecutive lifted vertices. -/
noncomputable def orientedArcEdgeCycleSegment (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    Path (orientedArcEdgeCycleVertex K c d₀ i.castSucc)
      (orientedArcEdgeCycleVertex K c d₀ i.succ) :=
  (orientedArcEdgePath K c
    (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)).cast rfl
      (orientedArcEdgeCycleVertex_succ_eq_finish K c d₀ i)

theorem range_orientedArcEdgeCycleSegment (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    range (orientedArcEdgeCycleSegment K c d₀ i) =
      arcEdgeClosedCarrier K c (orientedArcEdgeCycleEdge K c d₀ i).1 := by
  change range ((orientedArcEdgePath K c
    (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)).cast rfl
      (orientedArcEdgeCycleVertex_succ_eq_finish K c d₀ i)) = _
  rw [Path.cast_coe]
  simpa only [orientedArcEdgeCycleEdge] using
    range_orientedArcEdgePath K c
      (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)

theorem orientedArcEdgeCycleSegment_injective (d₀ : OrientedArcEdge K c)
    (i : Fin (orientedArcEdgeCycleLength K c d₀)) :
    Function.Injective (orientedArcEdgeCycleSegment K c d₀ i) := by
  change Function.Injective ((orientedArcEdgePath K c
    (((orientedArcEdgeSuccessor K c) ^ i.val) d₀)).cast rfl
      (orientedArcEdgeCycleVertex_succ_eq_finish K c d₀ i))
  exact orientedArcEdgePath_injective K c _

theorem cycleSegment_intersection_subset (d₀ : OrientedArcEdge K c)
    {i j : Fin (orientedArcEdgeCycleLength K c d₀)} (hij : i.val < j.val) :
    range (orientedArcEdgeCycleSegment K c d₀ i) ∩
        range (orientedArcEdgeCycleSegment K c d₀ j) ⊆
      if i.val = 0 ∧
          j.val + 1 = orientedArcEdgeCycleLength K c d₀ then
        {orientedArcEdgeCycleVertex K c d₀ j.castSucc,
          orientedArcEdgeCycleVertex K c d₀ 0}
      else {orientedArcEdgeCycleVertex K c d₀ j.castSucc} := by
  intro q hq
  rw [range_orientedArcEdgeCycleSegment,
    range_orientedArcEdgeCycleSegment] at hq
  rcases cycleEdge_intersection_of_lt K c d₀ hij hq.1 hq.2 with
      hadjacent | hclosing
  · have hindex : i.succ = j.castSucc := by
      apply Fin.ext
      exact hadjacent.1.symm
    have hqStart : q = orientedArcEdgeCycleVertex K c d₀ j.castSucc := by
      calc
        q = (orientedArcEdgeFinish K c
            (orientedArcEdgeCycleEdge K c d₀ i)).1 := hadjacent.2
        _ = orientedArcEdgeCycleVertex K c d₀ i.succ :=
          (orientedArcEdgeCycleVertex_succ_eq_finish K c d₀ i).symm
        _ = orientedArcEdgeCycleVertex K c d₀ j.castSucc :=
          congrArg (orientedArcEdgeCycleVertex K c d₀) hindex
    split_ifs
    · exact Or.inl hqStart
    · exact hqStart
  · have hqZero : q = orientedArcEdgeCycleVertex K c d₀ 0 := by
      change q = (orientedArcEdgeStart K c
        (((orientedArcEdgeSuccessor K c) ^ 0) d₀)).1
      rw [pow_zero, Equiv.Perm.one_apply]
      have hiEdge : orientedArcEdgeCycleEdge K c d₀ i = d₀ := by
        change ((orientedArcEdgeSuccessor K c) ^ i.val) d₀ = d₀
        rw [hclosing.1, pow_zero, Equiv.Perm.one_apply]
      exact hclosing.2.2.trans
        (congrArg (fun d ↦ (orientedArcEdgeStart K c d).1) hiEdge)
    rw [if_pos ⟨hclosing.1, hclosing.2.1⟩]
    exact Or.inr hqZero

theorem iUnion_cycleEdgeClosedCarrier_eq_univ (d₀ : OrientedArcEdge K c) :
    (⋃ i : Fin (orientedArcEdgeCycleLength K c d₀),
      arcEdgeClosedCarrier K c (orientedArcEdgeCycleEdge K c d₀ i).1) = univ := by
  apply Subset.antisymm
  · exact subset_univ _
  · intro q _
    have hqOrbit : q ∈ arcEdgeOrbitCarrier K c d₀ := by
      rw [arcEdgeOrbitCarrier_eq_univ K c d₀]
      exact mem_univ q
    obtain ⟨e, heOrbit, hqe⟩ := mem_iUnion₂.mp hqOrbit
    obtain ⟨i, hi⟩ := orientedArcEdgeCycleEdge_fst_surjective K c d₀ e
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change (orientedArcEdgeCycleEdge K c d₀ i).1 = e at hi
    rw [hi]
    exact hqe

/-- Concatenation of every edge in the successor cycle. -/
noncomputable def orientedArcEdgeCyclePath (d₀ : OrientedArcEdge K c) :
    Path (orientedArcEdgeCycleVertex K c d₀ 0)
      (orientedArcEdgeCycleVertex K c d₀
        (Fin.last (orientedArcEdgeCycleLength K c d₀))) :=
  pathConcatPositive (orientedArcEdgeCycleLength_pos K c d₀)
    (orientedArcEdgeCycleVertex K c d₀)
    (orientedArcEdgeCycleSegment K c d₀)

theorem range_orientedArcEdgeCyclePath (d₀ : OrientedArcEdge K c) :
    range (orientedArcEdgeCyclePath K c d₀) = univ := by
  have hpos := orientedArcEdgeCycleLength_pos K c d₀
  rw [orientedArcEdgeCyclePath]
  rw [range_pathConcatPositive hpos
    (p := orientedArcEdgeCycleVertex K c d₀)
    (F := orientedArcEdgeCycleSegment K c d₀)]
  simp_rw [range_orientedArcEdgeCycleSegment]
  exact iUnion_cycleEdgeClosedCarrier_eq_univ K c d₀

theorem orientedArcEdgeCycleVertex_last_eq_zero (d₀ : OrientedArcEdge K c) :
    orientedArcEdgeCycleVertex K c d₀
        (Fin.last (orientedArcEdgeCycleLength K c d₀)) =
      orientedArcEdgeCycleVertex K c d₀ 0 := by
  change (orientedArcEdgeStart K c
      (((orientedArcEdgeSuccessor K c) ^
        (orientedArcEdgeCycleLength K c d₀)) d₀)).1 =
    (orientedArcEdgeStart K c
      (((orientedArcEdgeSuccessor K c) ^ 0) d₀)).1
  rw [successor_pow_cycleLength_apply, pow_zero, Equiv.Perm.one_apply]

theorem orientedArcEdgeCyclePath_injOn_lt_one (d₀ : OrientedArcEdge K c) :
    Set.InjOn (orientedArcEdgeCyclePath K c d₀)
      {t : unitInterval | (t : ℝ) < 1} := by
  change Set.InjOn
    (pathConcatPositive (orientedArcEdgeCycleLength_pos K c d₀)
      (orientedArcEdgeCycleVertex K c d₀)
      (orientedArcEdgeCycleSegment K c d₀)) _
  exact pathConcatPositive_injOn_cycle
    (two_le_orientedArcEdgeCycleLength K c d₀)
    (orientedArcEdgeCycleVertex K c d₀)
    (orientedArcEdgeCycleSegment K c d₀)
    (orientedArcEdgeCycleVertex_last_eq_zero K c d₀)
    (orientedArcEdgeCycleSegment_injective K c d₀)
    (fun _ _ hij ↦ cycleSegment_intersection_subset K c d₀ hij)

/-- The component-wide edge traversal as a simple closed curve on the real fundamental
interval. -/
noncomputable def boundaryComponentSimpleClosedCurve :
    SimpleClosedCurve (K.BoundaryComponentType c) := by
  let d₀ := baseOrientedArcEdge K c
  let γ := orientedArcEdgeCyclePath K c d₀
  refine
    { toFun := γ.extend
      endpoint_eq := ?_
      continuousOn := γ.continuous_extend.continuousOn
      bijectiveOnHalfOpen := ?_ }
  · calc
      γ.extend 0 = orientedArcEdgeCycleVertex K c d₀ 0 := γ.extend_zero
      _ = orientedArcEdgeCycleVertex K c d₀
          (Fin.last (orientedArcEdgeCycleLength K c d₀)) :=
        (orientedArcEdgeCycleVertex_last_eq_zero K c d₀).symm
      _ = γ.extend 1 := γ.extend_one.symm
  · constructor
    · intro _ _
      exact mem_univ _
    · constructor
      · intro s hs t ht hst
        let sI : unitInterval := ⟨s, hs.1, hs.2.le⟩
        let tI : unitInterval := ⟨t, ht.1, ht.2.le⟩
        have hpath : γ sI = γ tI := by
          change γ.extend (sI : ℝ) = γ.extend (tI : ℝ) at hst
          rwa [γ.extend_extends', γ.extend_extends'] at hst
        have hI : sI = tI :=
          orientedArcEdgeCyclePath_injOn_lt_one K c d₀
            (show (sI : ℝ) < 1 from hs.2)
            (show (tI : ℝ) < 1 from ht.2) hpath
        exact congrArg Subtype.val hI
      · intro y _
        have hy : y ∈ range γ := by
          rw [range_orientedArcEdgeCyclePath K c d₀]
          exact mem_univ y
        obtain ⟨u, hu⟩ := hy
        by_cases huOne : u = 1
        · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
          rw [γ.extend_zero]
          calc
            orientedArcEdgeCycleVertex K c d₀ 0 =
                orientedArcEdgeCycleVertex K c d₀
                  (Fin.last (orientedArcEdgeCycleLength K c d₀)) :=
              (orientedArcEdgeCycleVertex_last_eq_zero K c d₀).symm
            _ = γ 1 := γ.target.symm
            _ = y := by simpa only [huOne] using hu
        · have huValNe : (u : ℝ) ≠ 1 := by
            intro h
            exact huOne (Subtype.ext h)
          have huLt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 huValNe
          refine ⟨(u : ℝ), ⟨u.2.1, huLt⟩, ?_⟩
          rw [γ.extend_extends']
          exact hu

/-- Explicit classification of a connected compact frontier component as a circle. -/
noncomputable def boundaryComponentCircleHomeomorph :
    Circle ≃ₜ K.BoundaryComponentType c :=
  (boundaryComponentSimpleClosedCurve K c).toCircleHomeomorph

/-- The circle parametrization followed by the inclusion into the ambient Riemann surface. -/
noncomputable def boundaryComponentCircleParametrization : Circle → X :=
  K.boundaryComponentInclusion c ∘ boundaryComponentCircleHomeomorph K c

theorem boundaryComponentCircleParametrization_isEmbedding :
    IsEmbedding (boundaryComponentCircleParametrization K c) :=
  (K.boundaryComponentInclusion_isEmbedding c).comp
    (boundaryComponentCircleHomeomorph K c).isEmbedding

end BoundaryComponentType

end AmbientC1CompactSurface

end

end Submission
