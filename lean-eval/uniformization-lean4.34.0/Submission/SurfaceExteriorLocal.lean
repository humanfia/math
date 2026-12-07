import Submission.FiniteComplementComponents
import Mathlib.Analysis.Convex.Topology

open LeanEval.Geometry
open scoped Manifold

namespace Submission

open Set
open ComplexCoordinateDisk

/-- A ball centered at a frontier point has a connected part on the complementary side whenever
that side is convex. -/
theorem isConnected_ball_diff_of_convex_compl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Set E} (hconvex : Convex ℝ Hᶜ) {c : E}
    (hc : c ∈ frontier H) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ H) := by
  have hcClosure : c ∈ closure Hᶜ := by
    rw [frontier_eq_closure_inter_closure] at hc
    exact hc.2
  have hnonempty : (Metric.ball c r \ H).Nonempty := by
    rw [sdiff_eq]
    exact mem_closure_iff.mp hcClosure (Metric.ball c r) Metric.isOpen_ball
      (Metric.mem_ball_self hr)
  exact ⟨hnonempty, (convex_ball c r).inter hconvex |>.isPreconnected⟩

theorem convex_compl_coordinateHalfPlane :
    Convex ℝ (coordinateHalfPlaneᶜ : Set (ℝ × ℝ)) := by
  rw [show (coordinateHalfPlaneᶜ : Set (ℝ × ℝ)) =
      Set.Iio 0 ×ˢ (univ : Set ℝ) by
    ext q
    simp only [coordinateHalfPlane, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_le, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]]
  exact (convex_Iio (𝕜 := ℝ) (0 : ℝ)).prod
    (convex_univ : Convex ℝ (univ : Set ℝ))

theorem convex_compl_coordinateWedge :
    Convex ℝ (coordinateWedgeᶜ : Set (ℝ × ℝ)) := by
  rw [show (coordinateWedgeᶜ : Set (ℝ × ℝ)) =
      Set.Ioi 0 ×ˢ Set.Ioi 0 by
    ext q
    simp only [coordinateWedge, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_or, not_le, Set.mem_prod, Set.mem_Ioi]]
  exact (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).prod
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ))

/-- A partial homeomorphism which straightens `K` to a set with convex complement supplies an
open chart neighborhood whose whole exterior part is connected. -/
theorem exists_local_connected_exterior_of_isImage
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {K : Set X} {H : Set E} {p : X}
    (hpSource : p ∈ e.source) (hpFrontier : p ∈ frontier K)
    (himage : e.IsImage K H) (hconvex : Convex ℝ Hᶜ) :
    ∃ U : Set X,
      IsOpen U ∧ p ∈ U ∧ U ⊆ e.source ∧ IsConnected (U \ K) := by
  have hepTarget : e p ∈ e.target := e.map_source hpSource
  obtain ⟨r, hr, hballTarget⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds hepTarget)
  let B : Set E := Metric.ball (e p) r
  let U : Set X := e.source ∩ e ⁻¹' B
  have hUopen : IsOpen U :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : p ∈ U :=
    ⟨hpSource, Metric.mem_ball_self hr⟩
  have hBimage : e.IsImage (e ⁻¹' B) B :=
    OpenPartialHomeomorph.IsImage.of_preimage_eq rfl
  have hdiffImage : e.IsImage ((e ⁻¹' B) \ K) (B \ H) :=
    hBimage.diff himage
  have himageEq : e '' (U \ K) = B \ H := by
    calc
      e '' (U \ K) = e '' (e.source ∩ ((e ⁻¹' B) \ K)) := by
        congr 1
        ext q
        simp only [U, mem_sdiff, mem_inter_iff, mem_preimage]
        tauto
      _ = e.target ∩ (B \ H) := hdiffImage.image_eq
      _ = B \ H := inter_eq_right.mpr
        (sdiff_subset.trans hballTarget)
  have hsourceSubset : U \ K ⊆ e.source := by
    intro q hq
    exact hq.1.1
  let exteriorHomeomorph : (U \ K : Set X) ≃ₜ (B \ H : Set E) :=
    e.homeomorphOfImageSubsetSource hsourceSubset himageEq
  have hepFrontier : e p ∈ frontier H :=
    (himage.frontier.apply_mem_iff hpSource).mpr hpFrontier
  have htargetConnected : IsConnected (B \ H) := by
    exact isConnected_ball_diff_of_convex_compl hconvex hepFrontier hr
  let htargetConnectedSpace : ConnectedSpace (B \ H : Set E) :=
    Subtype.connectedSpace htargetConnected
  have hsourceConnectedSpace : ConnectedSpace (U \ K : Set X) :=
    exteriorHomeomorph.connectedSpace_iff.mpr htargetConnectedSpace
  have hsourceConnected : IsConnected (U \ K) :=
    isConnected_iff_connectedSpace.mpr hsourceConnectedSpace
  exact ⟨U, hUopen, hpU, inter_subset_left, hsourceConnected⟩

/-- The proposition-level version of `exists_local_connected_exterior_of_isImage`. -/
theorem exists_local_preconnected_exterior_of_isImage
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {K : Set X} {H : Set E} {p : X}
    (hpSource : p ∈ e.source) (hpFrontier : p ∈ frontier K)
    (himage : e.IsImage K H) (hconvex : Convex ℝ Hᶜ) :
    ∃ U : Set X,
      IsOpen U ∧ p ∈ U ∧ (U \ K).Nonempty ∧ IsPreconnected (U \ K) := by
  obtain ⟨U, hUopen, hpU, _hUsource, hUconnected⟩ :=
    exists_local_connected_exterior_of_isImage
      e hpSource hpFrontier himage hconvex
  exact ⟨U, hUopen, hpU, hUconnected.nonempty,
    hUconnected.isPreconnected⟩

namespace ComplexCoordinateDisk.RegularizedFamily

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {n : ℕ} {D Dplus : Fin n → ComplexCoordinateDisk X}

/-- The ambient inverse-function chart at a frontier point lying on exactly one active circle. -/
theorem exists_ambient_singleBoundaryChart
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i : Fin n} (hactive : R.activeBoundaryIndices p = {i}) :
    ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧
        e.IsImage (coordinateDiskFamilyCarrier R.chosen) coordinateHalfPlane := by
  have hi : i ∈ R.activeBoundaryIndices p := by
    rw [hactive]
    simp
  have hpBoundary : p ∈ (R.chosen i).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p i).mp hi
  obtain ⟨t, _htPeriod, htp⟩ :=
    (R.chosen i).boundaryCarrier_subset_circleMap_image_Icc hpBoundary
  let e0 := (R.chosen i).surfaceSingleBoundaryChart t
  have hpE0 : p ∈ e0.source := by
    rw [← htp]
    exact (R.chosen i).circleMap_mem_surfaceSingleBoundaryChart_source t
  let o := R.inactiveAvoidanceNeighborhood p
  have ho : IsOpen o := R.isOpen_inactiveAvoidanceNeighborhood p
  have hpo : p ∈ o :=
    R.mem_inactiveAvoidanceNeighborhood_of_mem_frontier hp
  let e := e0.restrOpen o ho
  have himage0 : e0.IsImage (R.chosen i).carrier coordinateHalfPlane :=
    (R.chosen i).surfaceSingleBoundaryChart_isImage_carrier t
  have himage : e.IsImage
      (coordinateDiskFamilyCarrier R.chosen) coordinateHalfPlane := by
    apply isImage_restrOpen_of_local_iff e0 himage0 o ho
    intro q hqo
    exact (R.mem_familyCarrier_iff_mem_singleton_of_mem_inactiveAvoidance
      hactive hqo).symm
  have hpE : p ∈ e.source := by
    change p ∈ (e0.restrOpen o ho).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpE0, hpo⟩
  exact ⟨e, hpE, himage⟩

/-- The ambient inverse-function chart at a transverse double point of active circles. -/
theorem exists_ambient_doubleBoundaryChart_of_lt
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i j : Fin n} (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i < j) :
    ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧
        e.IsImage (coordinateDiskFamilyCarrier R.chosen) coordinateWedge := by
  have hpI : p ∈ (R.chosen i).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p i).mp hi
  have hpJ : p ∈ (R.chosen j).boundaryCarrier :=
    (R.mem_activeBoundaryIndices p j).mp hj
  obtain ⟨t, htPeriod, htp⟩ :=
    (R.chosen i).boundaryCarrier_subset_circleMap_image_Icc hpI
  have htCross : t ∈ (R.chosen i).crossingParameters (R.chosen j) := by
    refine ⟨htPeriod, ?_⟩
    change (R.chosen i).circleMap t ∈ (R.chosen j).boundaryCarrier
    rw [htp]
    exact hpJ
  have hc : (R.chosen j).center = (Dplus j).center :=
    R.chosen_center_eq_buffer hcenter j
  have htDomain : t ∈ (R.chosen i).transitionDomain (Dplus j) :=
    (R.chosen i).crossingParameters_subset_transitionDomain
      (Dplus j) (R.chosen j) hc (R.outer_radius_lt j) htCross
  have hvalue : (R.chosen i).squaredRadialTransition (Dplus j) t =
      (R.chosen j).radius ^ 2 := by
    apply (R.chosen i).squaredRadialTransition_eq_radius_sq_of_circleMap_mem_boundaryCarrier
      (Dplus j) (R.chosen j) hc
    rw [htp]
    exact hpJ
  have hregular := R.regular i j hij t htDomain hvalue
  let e0 := (R.chosen i).surfaceDoubleBoundaryChart
    (Dplus j) (R.chosen j) t htDomain hregular
  have hpE0 : p ∈ e0.source := by
    rw [← htp]
    exact (R.chosen i).circleMap_mem_surfaceDoubleBoundaryChart_source
      (Dplus j) (R.chosen j) t htDomain hregular
  let o := R.inactiveAvoidanceNeighborhood p
  have ho : IsOpen o := R.isOpen_inactiveAvoidanceNeighborhood p
  have hpo : p ∈ o :=
    R.mem_inactiveAvoidanceNeighborhood_of_mem_frontier hp
  let e := e0.restrOpen o ho
  have himage0 : e0.IsImage
      ((R.chosen i).carrier ∪ (R.chosen j).carrier) coordinateWedge :=
    (R.chosen i).surfaceDoubleBoundaryChart_isImage_union
      (Dplus j) (R.chosen j) hc t htDomain hregular
  have himage : e.IsImage
      (coordinateDiskFamilyCarrier R.chosen) coordinateWedge := by
    apply isImage_restrOpen_of_local_iff e0 himage0 o ho
    intro q hqo
    exact (R.mem_familyCarrier_iff_mem_pair_of_mem_inactiveAvoidance
      hi hj hij.ne hqo).symm
  have hpE : p ∈ e.source := by
    change p ∈ (e0.restrOpen o ho).source
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hpE0, hpo⟩
  exact ⟨e, hpE, himage⟩

theorem exists_ambient_doubleBoundaryChart
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {p : X} (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i j : Fin n} (hi : i ∈ R.activeBoundaryIndices p)
    (hj : j ∈ R.activeBoundaryIndices p) (hij : i ≠ j) :
    ∃ e : OpenPartialHomeomorph X (ℝ × ℝ),
      p ∈ e.source ∧
        e.IsImage (coordinateDiskFamilyCarrier R.chosen) coordinateWedge := by
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · exact R.exists_ambient_doubleBoundaryChart_of_lt hcenter hp hi hj hijlt
  · exact R.exists_ambient_doubleBoundaryChart_of_lt hcenter hp hj hi hjilt

/-- The exterior of a finite regularized disk union is locally connected through every frontier
point. -/
theorem hasLocallyPreconnectedExterior
    [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) :
    HasLocallyPreconnectedExterior
      (coordinateDiskFamilyCarrier R.chosen) := by
  intro p hp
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
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨e, hpE, himage⟩ :=
      R.exists_ambient_singleBoundaryChart hp hi
    exact exists_local_preconnected_exterior_of_isImage
      e hpE hp himage convex_compl_coordinateHalfPlane
  · obtain ⟨i, j, hij, hpair⟩ := Finset.card_eq_two.mp hcard
    have hi : i ∈ R.activeBoundaryIndices p := by
      rw [hpair]
      simp
    have hj : j ∈ R.activeBoundaryIndices p := by
      rw [hpair]
      simp
    obtain ⟨e, hpE, himage⟩ :=
      R.exists_ambient_doubleBoundaryChart hcenter hp hi hj hij
    exact exists_local_preconnected_exterior_of_isImage
      e hpE hp himage convex_compl_coordinateWedge

end ComplexCoordinateDisk.RegularizedFamily

namespace RegularizedCompactSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold mℂ 1 X]

/-- A finite regularized compact surface has only finitely many ambient complementary
components. -/
theorem finite_connectedComponents_compl (K : RegularizedCompactSurface X) :
    Finite (ConnectedComponents (K.carrierᶜ : Set X)) := by
  let _ : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace ℂ X
  let _ : LocallyConnectedSpace X := inferInstance
  exact HasLocallyPreconnectedExterior.finite_connectedComponents_compl
    K.isCompact_carrier K.carrier_nonempty
      (K.regularized.hasLocallyPreconnectedExterior K.center_eq)

end RegularizedCompactSurface

end Submission
