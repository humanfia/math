module

public import Poincare.Geometrization.Chapter04.FiniteRankNumerics
public import Poincare.Geometrization.Chapter04.FiniteRankOne
public import Poincare.Geometrization.Chapter04.FiniteRankPointwise

@[expose] public section

/-!
# GC blueprint, Chapter 4: finite-rank distance-coordinate charts

This file assembles AC28.  The preliminary declarations below record domain
restriction, centering of the AC27 coordinate map, and the exact chart object
appearing in the statement.
-/

open Set Topology
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03 MeasureTheory

/-- The unique pair of a rank-one configuration. -/
def rankOneAnchor {X : Type*} (a b : X) (_i : Fin 1) (side : Bool) : X :=
  addedPairAnchor a b side

@[simp] theorem rankOneAnchor_false
    {X : Type*} (a b : X) (i : Fin 1) :
    rankOneAnchor a b i false = a := by
  simp [rankOneAnchor, addedPairAnchor]

@[simp] theorem rankOneAnchor_true
    {X : Type*} (a b : X) (i : Fin 1) :
    rankOneAnchor a b i true = b := by
  simp [rankOneAnchor, addedPairAnchor]

theorem rankOneAnchor_injective
    {X : Type*} {a b : X} (hab : a ≠ b) :
    Function.Injective
      (fun p : Fin 1 × Bool ↦ rankOneAnchor a b p.1 p.2) := by
  rintro ⟨i, side₁⟩ ⟨j, side₂⟩ h
  have hij : i = j := Subsingleton.elim _ _
  subst j
  cases side₁ <;> cases side₂ <;>
    simp_all [rankOneAnchor, addedPairAnchor]

/-- The geometric rank-one seed gives the first admissible member of AC28's
finite hierarchy. -/
theorem exists_rankOne_pointwisePairedConfiguration
    {X : Type*} [MetricSpace X] [Nontrivial X]
    (hX : IsMetricLengthSpace X)
    {Ω O : Set X} (hOopen : IsOpen O) (hOnonempty : O.Nonempty)
    (hOΩ : O ⊆ Ω) {τ : ℝ} (hτ : 0 < τ) (hτone : τ ≤ 1) :
    Nonempty (PointwisePairedConfiguration X Ω O 1 τ) := by
  obtain ⟨q, a, b, hqO, haO, hbO, hab, hangle⟩ :=
    exists_rankOne_almostOpposite_pair hX hOopen hOnonempty hτ hτone
  refine ⟨{
    center := q
    center_mem_open := hqO
    anchor := rankOneAnchor a b
    anchor_injective := rankOneAnchor_injective hab
    anchor_mem_region := ?_
    opposite_angle := ?_
    cross_angle := ?_ }⟩
  · intro i side
    cases side
    · simpa using hOΩ haO
    · simpa using hOΩ hbO
  · intro i
    simpa using hangle
  · intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim

/-- AC23 and AC15 bound every admissible member of the finite hierarchy by
the Hausdorff dimension of the common comparison region. -/
theorem finiteRank_pointwise_rank_le
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    {Ω O : Set X} (hOopen : IsOpen O) (hOΩ : O ⊆ Ω)
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1)
    (hdim : dimH Ω ≤ (n : ℝ≥0∞))
    (C : PointwisePairedConfiguration X Ω O k
      (finiteRankThreshold n k)) :
    k ≤ n := by
  let I := C.toInitialPairedConfiguration hOopen hOΩ hfour
  have hδ : 0 < 2 * finiteRankThreshold n k := by
    exact mul_pos (by norm_num) (finiteRankThreshold_pos n k)
  have hδk : 2 * finiteRankThreshold n k ≤ 1 / (100 * (k : ℝ)) :=
    finiteRankThreshold_two_mul_le hk hkn
  obtain ⟨L⟩ := exists_localPairedPacket hk hδ hδk I
  have hdomain : L.packet.domain ⊆ Ω := by
    intro x hx
    have hxRegion := L.packet.domain_subset_region hx
    have hregion : L.packet.region = Ω := by
      calc
        L.packet.region = I.region := L.region_eq
        _ = Ω := rfl
    rwa [hregion] at hxRegion
  have hdimDomain : dimH L.packet.domain ≤ (n : ℝ≥0∞) :=
    (dimH_mono hdomain).trans hdim
  exact pairedPacket_rank_le hX hcomplete hk hδ hδk
    L.lowerBound_pos L.lowerBound_le_upperBound L.packet
    ⟨C.center, L.center_mem_domain⟩ hdimDomain

namespace PairedPacket

/-- Restrict the open domain of a paired packet without changing its common
comparison region or its anchors. -/
def restrictDomain
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (D : Set X)
    (hDopen : IsOpen D) (hDsub : D ⊆ P.domain) :
    PairedPacket X m δ a A where
  region := P.region
  domain := D
  domain_open := hDopen
  domain_subset_region := hDsub.trans P.domain_subset_region
  anchor := P.anchor
  anchor_injective := P.anchor_injective
  anchor_mem_region := P.anchor_mem_region
  distance_bounds z hz := P.distance_bounds z (hDsub hz)
  opposite_angle z hz := P.opposite_angle z (hDsub hz)
  cross_angle z hz := P.cross_angle z (hDsub hz)
  four_point := P.four_point

@[simp] theorem restrictDomain_region
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (D : Set X)
    (hDopen : IsOpen D) (hDsub : D ⊆ P.domain) :
    (P.restrictDomain D hDopen hDsub).region = P.region := rfl

@[simp] theorem restrictDomain_domain
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (D : Set X)
    (hDopen : IsOpen D) (hDsub : D ⊆ P.domain) :
    (P.restrictDomain D hDopen hDsub).domain = D := rfl

@[simp] theorem restrictDomain_anchor
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (D : Set X)
    (hDopen : IsOpen D) (hDsub : D ⊆ P.domain) :
    (P.restrictDomain D hDopen hDsub).anchor = P.anchor := rfl

end PairedPacket

/-- AC27's distance coordinates translated so that the chosen center maps to
the origin. -/
def centeredRankExclusionMap
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (q : X) (r : ℝ) (hr : 0 < r)
    (x : Metric.ball q r) : EuclideanSpace ℝ (Fin m) :=
  rankExclusionMap P q r x -
    rankExclusionMap P q r ⟨q, Metric.mem_ball_self hr⟩

@[simp] theorem centeredRankExclusionMap_apply
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (q : X) (r : ℝ) (hr : 0 < r)
    (x : Metric.ball q r) (i : Fin m) :
    centeredRankExclusionMap P q r hr x i =
      dist (x : X) (P.anchor i false) - dist q (P.anchor i false) := by
  rfl

@[simp] theorem centeredRankExclusionMap_center
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (q : X) (r : ℝ) (hr : 0 < r) :
    centeredRankExclusionMap P q r hr
      ⟨q, Metric.mem_ball_self hr⟩ = 0 := by
  simp [centeredRankExclusionMap]

theorem centeredRankExclusionMap_dist
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (q : X) (r : ℝ) (hr : 0 < r)
    (x y : Metric.ball q r) :
    dist (centeredRankExclusionMap P q r hr x)
        (centeredRankExclusionMap P q r hr y) =
      dist (rankExclusionMap P q r x) (rankExclusionMap P q r y) := by
  simp only [centeredRankExclusionMap, dist_sub_right]

/-- The full output object of AC28.  `coordinate_apply` records that this is
literally a centered distance-coordinate map, rather than merely an abstract
bilipschitz embedding. -/
structure FiniteRankChart
    (X : Type*) [MetricSpace X] (Ω O : Set X) (n : ℕ) (L : ℝ) where
  center : X
  center_mem_open : center ∈ O
  rank : ℕ
  one_le_rank : 1 ≤ rank
  rank_le_dimension : rank ≤ n
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset_open : Metric.ball center radius ⊆ O
  anchor : Fin rank → X
  anchor_mem_region : ∀ i, anchor i ∈ Ω
  toFun : Metric.ball center radius → EuclideanSpace ℝ (Fin rank)
  coordinate_apply : ∀ x i,
    toFun x i = dist (x : X) (anchor i) - dist center (anchor i)
  map_center : toFun ⟨center, Metric.mem_ball_self radius_pos⟩ = 0
  image_open : IsOpen (Set.range toFun)
  lower_bound : ∀ x y : Metric.ball center radius,
    L⁻¹ * dist (x : X) (y : X) ≤ dist (toFun x) (toFun y)
  upper_bound : ∀ x y : Metric.ball center radius,
    dist (toFun x) (toFun y) ≤ L * dist (x : X) (y : X)
  homeomorph : Metric.ball center radius ≃ₜ Set.range toFun
  homeomorph_apply : ∀ x,
    (homeomorph x : EuclideanSpace ℝ (Fin rank)) = toFun x

/-- Centering the AC27 chart preserves all distances and openness and produces
the exact chart object used by AC28. -/
theorem finiteRankChart_of_rankExclusion
    {X : Type*} [MetricSpace X] {Ω O : Set X} {n m : ℕ}
    {L δ β a A : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n)
    (P : PairedPacket X m δ a A) (hPΩ : P.region ⊆ Ω)
    {q : X} (hqO : q ∈ O) {r : ℝ} (hr : 0 < r)
    (hballO : Metric.ball q r ⊆ O)
    (C : RankExclusionChart P β q r)
    (hLlower : L⁻¹ ≤ rankIncreaseEpsilon β)
    (hLupper : Real.sqrt m ≤ L) :
    Nonempty (FiniteRankChart X Ω O n L) := by
  let F : Metric.ball q r → EuclideanSpace ℝ (Fin m) :=
    centeredRankExclusionMap P q r hr
  have hFcontinuous : Continuous F := by
    dsimp only [F, centeredRankExclusionMap]
    exact (rankExclusionMap_continuous P q r).sub continuous_const
  have hFopen : IsOpenMap F := by
    change IsOpenMap
      ((fun z : EuclideanSpace ℝ (Fin m) ↦
          z - rankExclusionMap P q r
            ⟨q, Metric.mem_ball_self hr⟩) ∘
        rankExclusionMap P q r)
    exact (isOpenMap_sub_right _).comp C.open_map
  have hFinjective : Function.Injective F := by
    intro x y hxy
    apply C.injective
    have hxy' := congrArg
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        z + rankExclusionMap P q r
          ⟨q, Metric.mem_ball_self hr⟩) hxy
    simpa only [F, centeredRankExclusionMap, sub_add_cancel] using hxy'
  have hFopenEmbedding : IsOpenEmbedding F :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      hFcontinuous hFinjective hFopen
  let e : Metric.ball q r ≃ₜ Set.range F :=
    hFopenEmbedding.isEmbedding.toHomeomorph
  refine ⟨{
    center := q
    center_mem_open := hqO
    rank := m
    one_le_rank := hm
    rank_le_dimension := hmn
    radius := r
    radius_pos := hr
    ball_subset_open := hballO
    anchor := fun i ↦ P.anchor i false
    anchor_mem_region := fun i ↦ hPΩ (P.anchor_mem_region i false)
    toFun := F
    coordinate_apply := ?_
    map_center := ?_
    image_open := hFopen.isOpen_range
    lower_bound := ?_
    upper_bound := ?_
    homeomorph := e
    homeomorph_apply := ?_ }⟩
  · intro x i
    exact centeredRankExclusionMap_apply P q r hr x i
  · exact centeredRankExclusionMap_center P q r hr
  · intro x y
    rw [centeredRankExclusionMap_dist]
    calc
      L⁻¹ * dist (x : X) (y : X) ≤
          rankIncreaseEpsilon β * dist (x : X) (y : X) :=
        mul_le_mul_of_nonneg_right hLlower dist_nonneg
      _ ≤ dist (rankExclusionMap P q r x)
          (rankExclusionMap P q r y) := by
        simpa only [Subtype.dist_eq] using C.lower_bound x y
  · intro x y
    rw [centeredRankExclusionMap_dist]
    calc
      dist (rankExclusionMap P q r x)
          (rankExclusionMap P q r y) ≤
          Real.sqrt m * dist (x : X) (y : X) := by
        simpa only [Subtype.dist_eq] using C.upper_bound x y
      _ ≤ L * dist (x : X) (y : X) :=
        mul_le_mul_of_nonneg_right hLupper dist_nonneg
  · intro x
    simp only [e, IsEmbedding.toHomeomorph_apply_coe]

set_option maxHeartbeats 2400000 in
/-- **AC28, a chart in every comparison neighborhood.**

The rank is chosen by a finite maximality argument.  AC23 and AC15 exclude
rank above `n`; AC26 converts any failure of the AC27 separation estimate
into the forbidden next-rank pointwise packet.  The resulting radius may
depend on the neighborhood, while the distortion depends only on `n`. -/
theorem chart_in_every_comparison_neighborhood
    {X : Type*} [MetricSpace X] [Nontrivial X]
    (hX : IsMetricLengthSpace X)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    {Ω O : Set X} (hOopen : IsOpen O) (hOnonempty : O.Nonempty)
    (hOΩ : O ⊆ Ω)
    (hfour : HasFourPointLowerComparisonAtMinusOneOn Ω)
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH Ω ≤ (n : ℝ≥0∞)) :
    Nonempty (FiniteRankChart X Ω O n (finiteRankDistortion n)) := by
  classical
  let Admissible : ℕ → Prop := fun k ↦
    Nonempty (PointwisePairedConfiguration X Ω O k
      (finiteRankThreshold n k))
  have hτone : finiteRankThreshold n 1 ≤ 1 := by
    have hden : 0 < 400 * ((n : ℝ) + 1) := by positivity
    apply (finiteRankThreshold_le_top n 1).trans
    apply (div_le_iff₀ hden).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hAdmissibleOne : Admissible 1 := by
    simpa only [Admissible] using
      exists_rankOne_pointwisePairedConfiguration hX hOopen hOnonempty hOΩ
        (finiteRankThreshold_pos n 1) hτone
  let m : ℕ := Nat.findGreatest Admissible (n + 1)
  have hmBound : m ≤ n + 1 := by
    dsimp only [m]
    exact Nat.findGreatest_le _
  have hm : 1 ≤ m := by
    dsimp only [m]
    exact Nat.le_findGreatest (by omega) hAdmissibleOne
  have hmAdmissible : Admissible m := by
    dsimp only [m]
    exact Nat.findGreatest_spec (by omega) hAdmissibleOne
  change Nonempty (PointwisePairedConfiguration X Ω O m
    (finiteRankThreshold n m)) at hmAdmissible
  obtain ⟨C⟩ := hmAdmissible
  have hmn : m ≤ n :=
    finiteRank_pointwise_rank_le hX hcomplete hOopen hOΩ hfour
      hm hmBound hdim C
  have hnoNext :
      ¬Nonempty (PointwisePairedConfiguration X Ω O (m + 1)
        (finiteRankThreshold n (m + 1))) := by
    intro hnext
    have hnextAdmissible : Admissible (m + 1) := by
      simpa only [Admissible] using hnext
    have hlt : Nat.findGreatest Admissible (n + 1) < m + 1 := by
      simpa only [m] using Nat.lt_succ_self m
    exact (Nat.findGreatest_is_greatest hlt
      (Nat.succ_le_succ hmn)) hnextAdmissible
  let I := C.toInitialPairedConfiguration hOopen hOΩ hfour
  have hδ : 0 < 2 * finiteRankThreshold n m :=
    mul_pos (by norm_num) (finiteRankThreshold_pos n m)
  have hδm : 2 * finiteRankThreshold n m ≤ 1 / (100 * (m : ℝ)) :=
    finiteRankThreshold_two_mul_le hm hmBound
  obtain ⟨L⟩ := exists_localPairedPacket hm hδ hδm I
  let P₀ := L.packet
  let D : Set X := P₀.domain ∩ O
  have hDopen : IsOpen D := P₀.domain_open.inter hOopen
  have hDsub : D ⊆ P₀.domain := inter_subset_left
  let P := P₀.restrictDomain D hDopen hDsub
  have hcenterD : C.center ∈ D := ⟨L.center_mem_domain, C.center_mem_open⟩
  have hcenterP : C.center ∈ P.domain := by
    exact hcenterD
  have hP₀region : P₀.region = Ω := by
    calc
      P₀.region = I.region := L.region_eq
      _ = Ω := rfl
  have hPregion : P.region = Ω := by
    exact hP₀region
  have hPΩ : P.region ⊆ Ω := by
    rw [hPregion]
  have hPO : P.domain ⊆ O := by
    intro x hx
    exact hx.2
  let β : ℝ := finiteRankThreshold n (m + 1)
  have hβ : 0 < β := finiteRankThreshold_pos n (m + 1)
  have hβsmall : β ≤ 1 / (200 * ((m : ℝ) + 1)) :=
    finiteRankThreshold_succ_le_betaBound hmn
  have hδβ : 2 * finiteRankThreshold n m ≤ β / 100 := by
    exact (finiteRankThreshold_two_mul_eq_succ_div hmn).le
  have hno : HasNoRankIncrease P β := by
    apply hasNoRankIncrease_of_no_pointwisePairedConfiguration P hPO hPΩ
    simpa only [β] using hnoNext
  obtain ⟨s, hs, hballS⟩ :=
    Metric.isOpen_iff.mp P.domain_open C.center hcenterP
  have hscale : 0 < rankIncreaseScale β L.lowerBound L.upperBound := by
    have hε : 0 < rankIncreaseEpsilon β := by
      unfold rankIncreaseEpsilon
      exact sq_pos_of_pos (by positivity)
    have hK : 0 < hyperbolicFiniteDifferenceConstant
        L.lowerBound L.upperBound :=
      hyperbolicFiniteDifferenceConstant_pos L.lowerBound_pos
    unfold rankIncreaseScale
    exact lt_min (by norm_num)
      (lt_min (half_pos L.lowerBound_pos) (div_pos hε hK))
  let r : ℝ := min (s / 4)
    (rankIncreaseScale β L.lowerBound L.upperBound / 2)
  have hr : 0 < r := by
    dsimp only [r]
    exact lt_min (by positivity) (by positivity)
  have hball3 : Metric.ball C.center (3 * r) ⊆ P.domain := by
    intro x hx
    apply hballS
    rw [Metric.mem_ball] at hx ⊢
    have hrs : r ≤ s / 4 := min_le_left _ _
    linarith
  have hrScale : 2 * r ≤
      rankIncreaseScale β L.lowerBound L.upperBound := by
    have hrle : r ≤
        rankIncreaseScale β L.lowerBound L.upperBound / 2 :=
      min_le_right _ _
    linarith
  have hballO : Metric.ball C.center r ⊆ O := by
    intro x hx
    apply hPO
    apply hball3
    rw [Metric.mem_ball] at hx ⊢
    linarith
  obtain ⟨R⟩ := chart_from_exclusion_of_next_rank
    hm hβ hβsmall hδ hδβ L.lowerBound_pos
      L.lowerBound_le_upperBound P hX hcomplete hno hr hball3 hrScale
  exact finiteRankChart_of_rankExclusion hm hmn P hPΩ
    C.center_mem_open hr hballO R
    (finiteRankDistortion_inv_le_rankIncreaseEpsilon n m)
    (finiteRankDistortion_sqrt_le hmn)

end

end Poincare.Geometrization.Chapter04
