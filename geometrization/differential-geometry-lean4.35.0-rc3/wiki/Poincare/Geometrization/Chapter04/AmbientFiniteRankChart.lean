module

public import Poincare.Geometrization.Chapter04.FiniteRankChart
public import Poincare.Geometrization.Chapter04.IntrinsicLocalCompleteness

@[expose] public section

/-!
# GC blueprint, Chapter 4: intrinsic charts in the ambient metric

This file supplies the chart-transport step of AC29.  Equality of intrinsic
and ambient distances on a common comparison region preserves both the
distance-coordinate formula and the bilipschitz constants.  Shrinking the
chart using the ambient openness of its center neighborhood gives an actual
ambient ball, isometric to the corresponding intrinsic ball.  No length-space
assumption is made on an ambient ball subtype.
-/

open Set Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- An ambient distance-coordinate chart whose domain and anchors lie in
the intrinsic region `U`.  The inherited target containment can, in
particular, require the whole domain to lie in `V = B(p,R/2)`. -/
structure AmbientFiniteRankChart
    (X : Type*) [MetricSpace X] (U Ω V : Set X) (n : ℕ) (L : ℝ)
    extends FiniteRankChart X Ω V n L where
  ball_subset_intrinsicRegion : Metric.ball center radius ⊆ U
  anchor_mem_intrinsicRegion : ∀ i, anchor i ∈ U

namespace FiniteRankChart

theorem continuous
    {X : Type*} [MetricSpace X] {Ω O : Set X} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart X Ω O n L) : Continuous C.toFun := by
  have hfun : C.toFun = Subtype.val ∘ C.homeomorph := by
    funext x
    exact (C.homeomorph_apply x).symm
  rw [hfun]
  exact continuous_subtype_val.comp C.homeomorph.continuous

theorem isOpenMap
    {X : Type*} [MetricSpace X] {Ω O : Set X} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart X Ω O n L) : IsOpenMap C.toFun := by
  have hfun : C.toFun = Subtype.val ∘ C.homeomorph := by
    funext x
    exact (C.homeomorph_apply x).symm
  rw [hfun]
  exact C.image_open.isOpenMap_subtype_val.comp C.homeomorph.isOpenMap

theorem injective
    {X : Type*} [MetricSpace X] {Ω O : Set X} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart X Ω O n L) : Function.Injective C.toFun := by
  intro x y hxy
  apply C.homeomorph.injective
  apply Subtype.ext
  simpa only [C.homeomorph_apply] using hxy

end FiniteRankChart

/-- A sufficiently small intrinsic chart ball and the ambient ball have the
same points.  The reverse implication uses ambient-ball containment in the
image of `O`, so no global equality of the two metrics is required. -/
theorem mem_intrinsicChart_ball_iff_mem_ambient_ball
    {X : Type*} [MetricSpace X] {U : Set X}
    [MetricSpace (IntrinsicRegion U)]
    {ΩI O : Set (IntrinsicRegion U)} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart (IntrinsicRegion U) ΩI O n L)
    (hOΩ : O ⊆ ΩI)
    (heq : ∀ u v : IntrinsicRegion U, u ∈ ΩI → v ∈ ΩI →
      dist u v = dist (u : X) (v : X))
    {r : ℝ} (hr : r ≤ C.radius)
    (hball : Metric.ball (C.center : X) r ⊆
      (fun u : IntrinsicRegion U ↦ (u : X)) '' O)
    (z : IntrinsicRegion U) :
    z ∈ Metric.ball C.center r ↔
      (z : X) ∈ Metric.ball (C.center : X) r := by
  have hcenter : C.center ∈ ΩI := hOΩ C.center_mem_open
  constructor
  · intro hz
    have hzO : z ∈ O := C.ball_subset_open (Metric.ball_subset_ball hr hz)
    rw [Metric.mem_ball] at hz ⊢
    rwa [heq z C.center (hOΩ hzO) hcenter] at hz
  · intro hz
    obtain ⟨w, hwO, hwz⟩ := hball hz
    have hwz' : w = z := IntrinsicRegion.ext hwz
    subst w
    rw [Metric.mem_ball, heq z C.center (hOΩ hwO) hcenter]
    exact Metric.mem_ball.mp hz

/-- The canonical identification of the two small chart balls is an
isometry, not merely a homeomorphism. -/
def intrinsicChartBallIsometryEquiv
    {X : Type*} [MetricSpace X] {U : Set X}
    [MetricSpace (IntrinsicRegion U)]
    {ΩI O : Set (IntrinsicRegion U)} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart (IntrinsicRegion U) ΩI O n L)
    (hOΩ : O ⊆ ΩI)
    (heq : ∀ u v : IntrinsicRegion U, u ∈ ΩI → v ∈ ΩI →
      dist u v = dist (u : X) (v : X))
    {r : ℝ} (hr : r ≤ C.radius)
    (hball : Metric.ball (C.center : X) r ⊆
      (fun u : IntrinsicRegion U ↦ (u : X)) '' O) :
    Metric.ball (C.center : X) r ≃ᵢ Metric.ball C.center r := by
  have hballU : Metric.ball (C.center : X) r ⊆ U := by
    intro z hz
    obtain ⟨w, _hwO, hwz⟩ := hball hz
    rw [← hwz]
    exact w.property
  let lift : Metric.ball (C.center : X) r → Metric.ball C.center r :=
    fun z ↦ ⟨⟨z, hballU z.property⟩,
      (mem_intrinsicChart_ball_iff_mem_ambient_ball C hOΩ heq hr hball _).2 z.property⟩
  refine {
    toFun := lift
    invFun := fun z ↦ ⟨((z : IntrinsicRegion U) : X),
      (mem_intrinsicChart_ball_iff_mem_ambient_ball C hOΩ heq hr hball _).1 z.property⟩
    left_inv := ?_
    right_inv := ?_
    isometry_toFun := ?_ }
  · intro z
    apply Subtype.ext
    rfl
  · intro z
    apply Subtype.ext
    apply IntrinsicRegion.ext
    rfl
  · apply isometry_iff_dist_eq.mpr
    intro x y
    change dist ((lift x : Metric.ball C.center r) : IntrinsicRegion U)
        ((lift y : Metric.ball C.center r) : IntrinsicRegion U) =
      dist (x : X) (y : X)
    exact heq _ _
      (hOΩ (C.ball_subset_open (Metric.ball_subset_ball hr (lift x).property)))
      (hOΩ (C.ball_subset_open (Metric.ball_subset_ball hr (lift y).property)))

@[simp] theorem intrinsicChartBallIsometryEquiv_coe
    {X : Type*} [MetricSpace X] {U : Set X}
    [MetricSpace (IntrinsicRegion U)]
    {ΩI O : Set (IntrinsicRegion U)} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart (IntrinsicRegion U) ΩI O n L)
    (hOΩ : O ⊆ ΩI)
    (heq : ∀ u v : IntrinsicRegion U, u ∈ ΩI → v ∈ ΩI →
      dist u v = dist (u : X) (v : X))
    {r : ℝ} (hr : r ≤ C.radius)
    (hball : Metric.ball (C.center : X) r ⊆
      (fun u : IntrinsicRegion U ↦ (u : X)) '' O)
    (x : Metric.ball (C.center : X) r) :
    (((intrinsicChartBallIsometryEquiv C hOΩ heq hr hball x :
      Metric.ball C.center r) : IntrinsicRegion U) : X) = (x : X) := rfl

/-- Transfer an intrinsic finite-rank chart to an actual ambient ball.
The output has the same center and rank, a radius no larger than the
original radius, and exactly the same distortion `L`. -/
theorem ambientFiniteRankChart_of_intrinsic
    {X : Type*} [MetricSpace X] {U : Set X}
    [MetricSpace (IntrinsicRegion U)]
    {ΩI O : Set (IntrinsicRegion U)} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart (IntrinsicRegion U) ΩI O n L)
    (hOΩ : O ⊆ ΩI)
    (heq : ∀ u v : IntrinsicRegion U, u ∈ ΩI → v ∈ ΩI →
      dist u v = dist (u : X) (v : X))
    (hOopen : IsOpen ((fun u : IntrinsicRegion U ↦ (u : X)) '' O))
    {Ω V : Set X}
    (hOV : (fun u : IntrinsicRegion U ↦ (u : X)) '' O ⊆ V)
    (hΩIΩ : (fun u : IntrinsicRegion U ↦ (u : X)) '' ΩI ⊆ Ω) :
    ∃ A : AmbientFiniteRankChart X U Ω V n L,
      A.center = (C.center : X) ∧ A.rank = C.rank ∧ A.radius ≤ C.radius := by
  have hcenterImage : (C.center : X) ∈
      (fun u : IntrinsicRegion U ↦ (u : X)) '' O :=
    ⟨C.center, C.center_mem_open, rfl⟩
  obtain ⟨s, hs, hballS⟩ := Metric.mem_nhds_iff.mp (hOopen.mem_nhds hcenterImage)
  let r : ℝ := min C.radius s
  have hr : 0 < r := lt_min C.radius_pos hs
  have hrRadius : r ≤ C.radius := min_le_left _ _
  have hball : Metric.ball (C.center : X) r ⊆
      (fun u : IntrinsicRegion U ↦ (u : X)) '' O :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hballS
  have hballU : Metric.ball (C.center : X) r ⊆ U := by
    intro z hz
    obtain ⟨w, _hwO, hwz⟩ := hball hz
    rw [← hwz]
    exact w.property
  let e : Metric.ball (C.center : X) r ≃ᵢ Metric.ball C.center r :=
    intrinsicChartBallIsometryEquiv C hOΩ heq hrRadius hball
  let inclusion : Metric.ball C.center r → Metric.ball C.center C.radius :=
    fun z ↦ ⟨z, Metric.ball_subset_ball hrRadius z.property⟩
  have hInclusionContinuous : Continuous inclusion := by
    exact continuous_subtype_val.subtype_mk _
  have hInclusionOpen : IsOpenMap inclusion := by
    exact Metric.isOpen_ball.isOpenMap_subtype_val.subtype_mk _
  have hInclusionInjective : Function.Injective inclusion := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg
      (fun z : Metric.ball C.center C.radius ↦ (z : IntrinsicRegion U)) hxy
  let F : Metric.ball (C.center : X) r → EuclideanSpace ℝ (Fin C.rank) :=
    C.toFun ∘ inclusion ∘ e
  have hFcontinuous : Continuous F :=
    C.continuous.comp (hInclusionContinuous.comp e.continuous)
  have hFopen : IsOpenMap F :=
    C.isOpenMap.comp (hInclusionOpen.comp e.toHomeomorph.isOpenMap)
  have hFinjective : Function.Injective F :=
    C.injective.comp (hInclusionInjective.comp e.injective)
  have hcoord : ∀ x i,
      F x i = dist (x : X) (C.anchor i : X) -
        dist (C.center : X) (C.anchor i : X) := by
    intro x i
    dsimp only [F, Function.comp_apply]
    rw [C.coordinate_apply,
      heq _ _ (hOΩ (C.ball_subset_open (inclusion (e x)).property))
        (C.anchor_mem_region i),
      heq _ _ (hOΩ C.center_mem_open) (C.anchor_mem_region i)]
    rfl
  have hFopenEmbedding : IsOpenEmbedding F :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hFcontinuous hFinjective hFopen
  let homeo : Metric.ball (C.center : X) r ≃ₜ Set.range F :=
    hFopenEmbedding.isEmbedding.toHomeomorph
  refine ⟨{
    center := (C.center : X)
    center_mem_open := hOV hcenterImage
    rank := C.rank
    one_le_rank := C.one_le_rank
    rank_le_dimension := C.rank_le_dimension
    radius := r
    radius_pos := hr
    ball_subset_open := hball.trans hOV
    anchor := fun i ↦ (C.anchor i : X)
    anchor_mem_region := fun i ↦ hΩIΩ ⟨C.anchor i, C.anchor_mem_region i, rfl⟩
    toFun := F
    coordinate_apply := hcoord
    map_center := ?_
    image_open := hFopen.isOpen_range
    lower_bound := ?_
    upper_bound := ?_
    homeomorph := homeo
    homeomorph_apply := ?_
    ball_subset_intrinsicRegion := hballU
    anchor_mem_intrinsicRegion := fun i ↦ (C.anchor i).property },
    rfl, rfl, hrRadius⟩
  · ext i
    simp only [hcoord, sub_self, PiLp.zero_apply]
  · intro x y
    have h := C.lower_bound (inclusion (e x)) (inclusion (e y))
    change L⁻¹ * dist (e x) (e y) ≤ dist (F x) (F y) at h
    simpa only [e.dist_eq, Subtype.dist_eq] using h
  · intro x y
    have h := C.upper_bound (inclusion (e x)) (inclusion (e y))
    change dist (F x) (F y) ≤ L * dist (e x) (e y) at h
    simpa only [e.dist_eq, Subtype.dist_eq] using h
  · intro x
    simp only [homeo, IsEmbedding.toHomeomorph_apply_coe]

/-- AC13's agreement of intrinsic and subspace topologies makes the ambient
image of every intrinsically open set open when `U` itself is open. -/
theorem isOpen_ambient_image_of_intrinsic
    {X : Type*} [MetricSpace X] {U : Set X}
    [MetricSpace (IntrinsicRegion U)]
    (H : IsIntrinsicMetricOn U) (hUopen : IsOpen U)
    {O : Set (IntrinsicRegion U)} (hOopen : IsOpen O) :
    IsOpen ((fun u : IntrinsicRegion U ↦ (u : X)) '' O) := by
  have h := hUopen.isOpenMap_subtype_val
    ((intrinsicRegionHomeomorphSubtype H) '' O)
    ((intrinsicRegionHomeomorphSubtype H).isOpenMap O hOopen)
  simpa only [Set.image_image, intrinsicRegionHomeomorphSubtype,
    IntrinsicRegion.equivSubtype, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk] using h

/-- **AC29, ambient chart transfer on an interior ball.**

The intrinsic-metric interface supplies topology agreement through AC13.
The sole metric comparison hypothesis is equality on `ΩI`, which can be
obtained from AC13 by placing `ΩI` in a sufficiently interior closed ball.
The entire output domain lies in the prescribed ambient `R/2`-ball. -/
theorem ambientFiniteRankChart_in_ball_of_intrinsic
    {X : Type*} [MetricSpace X] {U : Set X}
    [MetricSpace (IntrinsicRegion U)]
    (H : IsIntrinsicMetricOn U) (hUopen : IsOpen U)
    {ΩI O : Set (IntrinsicRegion U)} {n : ℕ} {L : ℝ}
    (C : FiniteRankChart (IntrinsicRegion U) ΩI O n L)
    (hOopen : IsOpen O) (hOΩ : O ⊆ ΩI)
    (heq : ∀ u v : IntrinsicRegion U, u ∈ ΩI → v ∈ ΩI →
      dist u v = dist (u : X) (v : X))
    {Ω : Set X} {p : X} {R : ℝ}
    (hOV : (fun u : IntrinsicRegion U ↦ (u : X)) '' O ⊆ Metric.ball p (R / 2))
    (hΩIΩ : (fun u : IntrinsicRegion U ↦ (u : X)) '' ΩI ⊆ Ω) :
    ∃ A : AmbientFiniteRankChart X U Ω (Metric.ball p (R / 2)) n L,
      A.center = (C.center : X) ∧ A.rank = C.rank ∧ A.radius ≤ C.radius := by
  exact ambientFiniteRankChart_of_intrinsic C hOΩ heq
    (isOpen_ambient_image_of_intrinsic H hUopen hOopen) hOV hΩIΩ

end

end Poincare.Geometrization.Chapter04
