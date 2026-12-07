module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Poincare.Geometrization.Chapter04.RankIncrease

@[expose] public section

/-!
# GC blueprint, Chapter 4: a chart from exclusion of the next rank

This file proves AC27.  Excluding the pointwise rank increase from AC26
forces one of the old distance coordinates to separate every two nearby
points.  AC23 supplies openness, so the restricted distance map is a
homeomorphism onto an open Euclidean image.
-/

open Set Topology

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- Exclusion hypothesis consumed by AC27.  It is enough to exclude every
rank increase obtained by adjoining a pair of points to the fixed packet. -/
def HasNoRankIncrease
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (β : ℝ) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ P.domain → y ∈ P.domain →
    ¬Nonempty (RankIncreasedPacketAt P β x y)

/-- The old `a_i` distance coordinates, restricted to the chart ball. -/
def rankExclusionMap
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (q : X) (r : ℝ)
    (x : Metric.ball q r) : EuclideanSpace ℝ (Fin m) :=
  pairedDistanceMapEuclidean P x

theorem rankExclusionMap_dist_le
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (q : X) (r : ℝ)
    (x y : Metric.ball q r) :
    dist (rankExclusionMap P q r x) (rankExclusionMap P q r y) ≤
      Real.sqrt m * dist x y := by
  exact pairedDistanceMapEuclidean_dist_le P x y

theorem rankExclusionMap_continuous
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (q : X) (r : ℝ) :
    Continuous (rankExclusionMap P q r) := by
  change Continuous
    (pairedDistanceMapEuclidean P ∘ ((↑) : Metric.ball q r → X))
  exact (pairedDistanceMapEuclidean_lipschitz P).continuous.comp
    continuous_subtype_val

/-- The smallness hierarchy in AC26 implies the numerical hypothesis needed
by AC23's open-map theorem. -/
theorem rankIncrease_delta_le_openMapScale
    {m : ℕ} {δ β : ℝ} (hm : 1 ≤ m)
    (_hβ : 0 < β) (hβsmall : β ≤ 1 / (200 * ((m : ℝ) + 1)))
    (hδβ : δ ≤ β / 100) :
    δ ≤ 1 / (100 * (m : ℝ)) := by
  have hmPos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hden : 0 < 200 * ((m : ℝ) + 1) := by positivity
  have hβm : β ≤ 1 / (m : ℝ) := by
    calc
      β ≤ 1 / (200 * ((m : ℝ) + 1)) := hβsmall
      _ ≤ 1 / (m : ℝ) := by
        apply (div_le_div_iff₀ hden hmPos).2
        nlinarith
  calc
    δ ≤ β / 100 := hδβ
    _ ≤ (1 / (m : ℝ)) / 100 :=
      div_le_div_of_nonneg_right hβm (by norm_num)
    _ = 1 / (100 * (m : ℝ)) := by field_simp

/-- The complete chart object produced by AC27. -/
structure RankExclusionChart
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (β : ℝ) (q : X) (r : ℝ) where
  image_open : IsOpen (Set.range (rankExclusionMap P q r))
  open_map : IsOpenMap (rankExclusionMap P q r)
  injective : Function.Injective (rankExclusionMap P q r)
  lower_bound : ∀ x y : Metric.ball q r,
    rankIncreaseEpsilon β * dist x y ≤
      dist (rankExclusionMap P q r x) (rankExclusionMap P q r y)
  upper_bound : ∀ x y : Metric.ball q r,
    dist (rankExclusionMap P q r x) (rankExclusionMap P q r y) ≤
      Real.sqrt m * dist x y
  homeomorph : Metric.ball q r ≃ₜ Set.range (rankExclusionMap P q r)
  homeomorph_apply : ∀ x,
    (homeomorph x : EuclideanSpace ℝ (Fin m)) = rankExclusionMap P q r x

set_option maxHeartbeats 1200000 in
/-- Exclusion of AC26's extra pair gives the printed lower Lipschitz bound. -/
theorem rankExclusionMap_lower_bound
    {X : Type*} [MetricSpace X] {m : ℕ}
    {δ β a A : ℝ}
    (hm : 1 ≤ m)
    (hβ : 0 < β)
    (hβsmall : β ≤ 1 / (200 * ((m : ℝ) + 1)))
    (hδ : 0 < δ) (hδβ : δ ≤ β / 100)
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A)
    (hX : IsMetricLengthSpace X)
    (hno : HasNoRankIncrease P β)
    {q : X} {r : ℝ} (hr : 0 < r)
    (hball3 : Metric.ball q (3 * r) ⊆ P.domain)
    (hrScale : 2 * r ≤ rankIncreaseScale β a A)
    (x y : Metric.ball q r) :
    rankIncreaseEpsilon β * dist x y ≤
      dist (rankExclusionMap P q r x) (rankExclusionMap P q r y) := by
  by_cases hxy : x = y
  · subst y
    simp
  have hxyVal : (x : X) ≠ (y : X) := by
    intro h
    exact hxy (Subtype.ext h)
  have hLpos : 0 < dist (x : X) (y : X) := dist_pos.mpr hxyVal
  have hxq : dist (x : X) q < r := Metric.mem_ball.mp x.property
  have hyq : dist (y : X) q < r := Metric.mem_ball.mp y.property
  have hxDomain : (x : X) ∈ P.domain := by
    apply hball3
    rw [Metric.mem_ball]
    linarith
  have hyDomain : (y : X) ∈ P.domain := by
    apply hball3
    rw [Metric.mem_ball]
    linarith
  have hxyLt : dist (x : X) (y : X) < 2 * r := by
    calc
      dist (x : X) (y : X) ≤ dist (x : X) q + dist q (y : X) :=
        dist_triangle _ _ _
      _ < r + r := add_lt_add hxq (by simpa only [dist_comm] using hyq)
      _ = 2 * r := by ring
  have hLscale : dist (x : X) (y : X) ≤ rankIncreaseScale β a A :=
    hxyLt.le.trans hrScale
  have hclosed :
      Metric.closedBall (x : X) (dist (x : X) (y : X)) ⊆ P.domain := by
    intro z hz
    apply hball3
    rw [Metric.mem_ball]
    have hzx : dist z (x : X) ≤ dist (x : X) (y : X) :=
      Metric.mem_closedBall.mp hz
    calc
      dist z q ≤ dist z (x : X) + dist (x : X) q := dist_triangle _ _ _
      _ < dist (x : X) (y : X) + r := add_lt_add_of_le_of_lt hzx hxq
      _ < 2 * r + r := by
        simpa only [add_comm] using add_lt_add_right hxyLt r
      _ = 3 * r := by ring
  by_contra hlower
  have hmapLt :
      dist (rankExclusionMap P q r x) (rankExclusionMap P q r y) <
        rankIncreaseEpsilon β * dist (x : X) (y : X) := by
    exact lt_of_not_ge (by simpa only [Subtype.dist_eq] using hlower)
  have hcoord : ∀ i : Fin m,
      |dist (x : X) (P.anchor i false) -
          dist (y : X) (P.anchor i false)| ≤
        rankIncreaseEpsilon β * dist (x : X) (y : X) := by
    intro i
    have happly :
        |dist (x : X) (P.anchor i false) -
            dist (y : X) (P.anchor i false)| ≤
          dist (rankExclusionMap P q r x) (rankExclusionMap P q r y) := by
      rw [dist_eq_norm]
      calc
        |dist (x : X) (P.anchor i false) -
            dist (y : X) (P.anchor i false)| =
            ‖(rankExclusionMap P q r x - rankExclusionMap P q r y) i‖ := by
          simp only [rankExclusionMap, pairedDistanceMapEuclidean_apply,
            pairedDistanceMap, PiLp.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖rankExclusionMap P q r x - rankExclusionMap P q r y‖ :=
          PiLp.norm_apply_le _ i
    exact happly.trans hmapLt.le
  have hincrease := quantitative_rank_increase_at_almostMidpoint
    hm hβ hβsmall hδ hδβ ha haA P hX hxDomain hyDomain
    hLpos hLscale hclosed hcoord
  exact (hno hxDomain hyDomain) hincrease

/-- AC23 remains open after restricting its domain to the open chart ball. -/
theorem rankExclusionMap_isOpenMap
    {X : Type*} [MetricSpace X]
    (hX : IsMetricLengthSpace X)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    {m : ℕ} {δ a A : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m))
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A)
    {q : X} {r : ℝ} (hball : Metric.ball q r ⊆ P.domain) :
    IsOpenMap (rankExclusionMap P q r) := by
  let inclusion : Metric.ball q r → P.domain :=
    fun x ↦ ⟨x, hball x.property⟩
  have hInclusionOpen : IsOpenMap inclusion := by
    dsimp only [inclusion]
    exact Metric.isOpen_ball.isOpenMap_subtype_val.subtype_mk _
  have hOpen := pairedDistanceMap_isOpenMap hX hcomplete hm hδ hδm ha haA P
  change IsOpenMap
    ((fun x : P.domain ↦ pairedDistanceMapEuclidean P x) ∘ inclusion)
  exact hOpen.comp hInclusionOpen

set_option maxHeartbeats 1400000 in
/-- **AC27, a chart from exclusion of the next rank.** -/
theorem chart_from_exclusion_of_next_rank
    {X : Type*} [MetricSpace X] {m : ℕ}
    {δ β a A : ℝ}
    (hm : 1 ≤ m)
    (hβ : 0 < β)
    (hβsmall : β ≤ 1 / (200 * ((m : ℝ) + 1)))
    (hδ : 0 < δ) (hδβ : δ ≤ β / 100)
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A)
    (hX : IsMetricLengthSpace X)
    (hcomplete : IsLocallyCompleteMetricSpace X)
    (hno : HasNoRankIncrease P β)
    {q : X} {r : ℝ} (hr : 0 < r)
    (hball3 : Metric.ball q (3 * r) ⊆ P.domain)
    (hrScale : 2 * r ≤ rankIncreaseScale β a A) :
    Nonempty (RankExclusionChart P β q r) := by
  have hball : Metric.ball q r ⊆ P.domain := by
    intro x hx
    apply hball3
    rw [Metric.mem_ball] at hx ⊢
    linarith
  have hδm : δ ≤ 1 / (100 * m) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      rankIncrease_delta_le_openMapScale hm hβ hβsmall hδβ
  have hopen : IsOpenMap (rankExclusionMap P q r) :=
    rankExclusionMap_isOpenMap hX hcomplete hm hδ hδm ha haA P hball
  have hlower : ∀ x y : Metric.ball q r,
      rankIncreaseEpsilon β * dist x y ≤
        dist (rankExclusionMap P q r x) (rankExclusionMap P q r y) :=
    rankExclusionMap_lower_bound hm hβ hβsmall hδ hδβ ha haA
      P hX hno hr hball3 hrScale
  have hεpos : 0 < rankIncreaseEpsilon β := by
    unfold rankIncreaseEpsilon
    positivity
  have hinjective : Function.Injective (rankExclusionMap P q r) := by
    intro x y hxy
    have h := hlower x y
    rw [hxy, dist_self] at h
    have hd : dist x y = 0 := by
      nlinarith [dist_nonneg (x := x) (y := y)]
    exact dist_eq_zero.mp hd
  have hcontinuous : Continuous (rankExclusionMap P q r) :=
    rankExclusionMap_continuous P q r
  have hopenEmbedding : IsOpenEmbedding (rankExclusionMap P q r) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      hcontinuous hinjective hopen
  let e : Metric.ball q r ≃ₜ Set.range (rankExclusionMap P q r) :=
    hopenEmbedding.isEmbedding.toHomeomorph
  refine ⟨{
    image_open := hopen.isOpen_range
    open_map := hopen
    injective := hinjective
    lower_bound := hlower
    upper_bound := rankExclusionMap_dist_le P q r
    homeomorph := e
    homeomorph_apply := ?_ }⟩
  intro x
  simp only [e, IsEmbedding.toHomeomorph_apply_coe]

end

end Poincare.Geometrization.Chapter04
