module

public import Poincare.Geometrization.Chapter04.AlmostRadialPoint

@[expose] public section

/-!
# GC blueprint, Chapter 4: paired correction moves

This file formalizes AC21.  It packages the source's paired comparison-angle
configuration and proves that one almost-radial step contracts the selected
distance coordinate, expands its paired coordinate, and changes all other
selected coordinates by at most the stated amount.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

theorem hyperbolicComparisonAngle_nonneg
    {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    0 ≤ hyperbolicComparisonAngle x y z := by
  exact Real.arccos_nonneg _

theorem hyperbolicComparisonAngle_le_pi
    {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    hyperbolicComparisonAngle x y z ≤ Real.pi := by
  exact Real.arccos_le_pi _

theorem hyperbolicComparisonAngle_swap
    {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    hyperbolicComparisonAngle x y z = hyperbolicComparisonAngle x z y := by
  unfold hyperbolicComparisonAngle
  rw [hyperbolicComparisonCosine_comm, dist_comm y z]

/-- The lower elementary cosine bound used to turn a cosine estimate back
into an angular estimate in AC21. -/
theorem sq_div_four_le_one_sub_cos {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w ^ 2 / 4 ≤ 1 - Real.cos w := by
  have hz0 : 0 ≤ w / 2 := by positivity
  have hz1 : w / 2 ≤ 1 / 2 := by linarith
  have hsinLower : 3 / 4 * (w / 2) ≤ Real.sin (w / 2) := by
    calc
      3 / 4 * (w / 2) ≤ w / 2 - (w / 2) ^ 3 / 6 := by
        nlinarith [sq_nonneg (w / 2),
          mul_nonneg (sq_nonneg (w / 2)) (sub_nonneg.mpr hz1)]
      _ ≤ Real.sin (w / 2) := Real.sin_ge_sub_cube hz0
  have hsin0 : 0 ≤ Real.sin (w / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hz0 (by linarith [Real.two_le_pi])
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 3 / 4 * (w / 2)) hsinLower
  have hident := Real.sin_sq_eq_half_sub (w / 2)
  rw [show 2 * (w / 2) = w by ring] at hident
  have hsq' : (3 / 4 * (w / 2)) ^ 2 ≤ Real.sin (w / 2) ^ 2 := by
    simpa [pow_two] using hsq
  nlinarith [sq_nonneg w]

noncomputable def pairedCorrectionScale (δ a A : ℝ) : ℝ :=
  min 1 (min (a / 2) (δ ^ 2 / hyperbolicFiniteDifferenceConstant a A))

theorem hyperbolicFiniteDifferenceConstant_pos
    {a A : ℝ} (ha : 0 < a) :
    0 < hyperbolicFiniteDifferenceConstant a A := by
  unfold hyperbolicFiniteDifferenceConstant
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  positivity

theorem finiteDifference_error_le
    {a A δ t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (htScale : t ≤ δ ^ 2 / hyperbolicFiniteDifferenceConstant a A) :
    hyperbolicFiniteDifferenceConstant a A * t ^ 2 ≤ δ ^ 2 * t := by
  have hK : 0 < hyperbolicFiniteDifferenceConstant a A :=
    hyperbolicFiniteDifferenceConstant_pos ha
  have hKt : hyperbolicFiniteDifferenceConstant a A * t ≤ δ ^ 2 :=
    by simpa [mul_comm] using (le_div_iff₀ hK).mp htScale
  calc
    hyperbolicFiniteDifferenceConstant a A * t ^ 2 =
        (hyperbolicFiniteDifferenceConstant a A * t) * t := by ring
    _ ≤ δ ^ 2 * t := mul_le_mul_of_nonneg_right hKt ht

/-- The exact paired comparison-angle packet used by AC21 and AC22. -/
structure PairedPacket
    (X : Type*) [MetricSpace X] (m : ℕ) (δ a A : ℝ) where
  region : Set X
  domain : Set X
  domain_open : IsOpen domain
  domain_subset_region : domain ⊆ region
  anchor : Fin m → Bool → X
  anchor_injective : Function.Injective (fun q : Fin m × Bool ↦ anchor q.1 q.2)
  anchor_mem_region : ∀ i side, anchor i side ∈ region
  distance_bounds : ∀ z ∈ domain, ∀ i side,
    a ≤ dist z (anchor i side) ∧ dist z (anchor i side) ≤ A
  opposite_angle : ∀ z ∈ domain, ∀ i,
    Real.pi - δ < hyperbolicComparisonAngle z (anchor i false) (anchor i true)
  cross_angle : ∀ z ∈ domain, ∀ {i j}, i ≠ j → ∀ side₁ side₂,
    Real.pi / 2 - δ <
      hyperbolicComparisonAngle z (anchor i side₁) (anchor j side₂)
  four_point : HasFourPointLowerComparisonAtMinusOneOn region

namespace PairedPacket

def toward {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (i : Fin m) (side : Bool) : X :=
  P.anchor i side

def away {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (i : Fin m) (side : Bool) : X :=
  P.anchor i (!side)

theorem opposite_angle_oriented
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) {z : X} (hz : z ∈ P.domain)
    (i : Fin m) (side : Bool) :
    Real.pi - δ <
      hyperbolicComparisonAngle z (P.toward i side) (P.away i side) := by
  cases side
  · exact P.opposite_angle z hz i
  · rw [hyperbolicComparisonAngle_swap]
    exact P.opposite_angle z hz i

end PairedPacket

theorem cos_anti_of_mem_Icc
    {x y : ℝ} (hx : x ∈ Set.Icc 0 Real.pi)
    (hy : y ∈ Set.Icc 0 Real.pi) (hxy : x ≤ y) :
    Real.cos y ≤ Real.cos x := by
  rwa [Real.strictAntiOn_cos.le_iff_ge hy hx]

theorem angle_lt_add_of_four_point
    {X : Type*} [MetricSpace X] {W : Set X} {p x y z : X} {α β : ℝ}
    (hfour : HasFourPointLowerComparisonAtMinusOneOn W)
    (hp : p ∈ W) (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (hxy : Real.pi - α ≤ hyperbolicComparisonAngle p x y)
    (hyz : Real.pi - β < hyperbolicComparisonAngle p y z) :
    hyperbolicComparisonAngle p z x < α + β := by
  have hsum := hfour p hp x hx y hy z hz
  linarith

/-- The complete output of the one-step paired correction in AC21. -/
structure PairedCorrectionMove
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (x : X) (i : Fin m)
    (side : Bool) (t : ℝ) where
  point : X
  point_mem_domain : point ∈ P.domain
  distance_eq : dist x point = t
  toward_drop_lower :
    (1 - δ ^ 2) * t ≤
      dist x (P.toward i side) - dist point (P.toward i side)
  toward_drop_upper :
    dist x (P.toward i side) - dist point (P.toward i side) ≤ t
  away_gain_lower :
    (1 - 3 * δ ^ 2) * t ≤
      dist point (P.away i side) - dist x (P.away i side)
  away_gain_upper :
    dist point (P.away i side) - dist x (P.away i side) ≤ t
  cross_change : ∀ j : Fin m, j ≠ i →
    |dist point (P.anchor j false) - dist x (P.anchor j false)| ≤
      6 * δ * t

set_option maxHeartbeats 800000 in
/-- **AC21, one geometric correction move.** -/
theorem exists_pairedCorrectionMove
    {X : Type*} [MetricSpace X] (hX : IsMetricLengthSpace X)
    {m : ℕ} {a A δ t : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hδm : δ ≤ 1 / (100 * m))
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A) {x : X} (hx : x ∈ P.domain)
    (i : Fin m) (side : Bool)
    (ht : 0 < t) (ht0 : t ≤ pairedCorrectionScale δ a A)
    (hball : Metric.closedBall x t ⊆ P.domain) :
    Nonempty (PairedCorrectionMove P x i side t) := by
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (100 : ℝ) ≤ 100 * m := by nlinarith
  have hfrac : (1 : ℝ) / (100 * m) ≤ 1 / 100 := by
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hδsmall : δ ≤ 1 / 100 := hδm.trans hfrac
  have htone : t ≤ 1 := ht0.trans (min_le_left _ _)
  have htrest : t ≤
      min (a / 2) (δ ^ 2 / hyperbolicFiniteDifferenceConstant a A) :=
    ht0.trans (min_le_right _ _)
  have hta : t ≤ a / 2 := htrest.trans (min_le_left _ _)
  have htK : t ≤ δ ^ 2 / hyperbolicFiniteDifferenceConstant a A :=
    htrest.trans (min_le_right _ _)
  have htsmall : t ≤ min 1 (a / 2) := le_min htone hta
  let u : X := P.toward i side
  let v : X := P.away i side
  have hxu := P.distance_bounds x hx i side
  obtain ⟨q⟩ := exists_almostRadialPoint hX hδ hδsmall ha haA
    hxu.1 hxu.2 ht htsmall
  let y : X := q.point
  have hxy : dist x y = t := q.distance_eq
  have hyx : dist y x = t := by simpa only [dist_comm] using hxy
  have hyV : y ∈ P.domain := by
    apply hball
    rw [Metric.mem_closedBall, hyx]
  have hxΩ : x ∈ P.region := P.domain_subset_region hx
  have hyΩ : y ∈ P.region := P.domain_subset_region hyV
  have huΩ : u ∈ P.region := P.anchor_mem_region i side
  have hvΩ : v ∈ P.region := P.anchor_mem_region i (!side)
  have hyuv : Real.pi - δ < hyperbolicComparisonAngle y u v := by
    exact P.opposite_angle_oriented hyV i side
  have hyvx : hyperbolicComparisonAngle y v x < 2 * δ := by
    have := angle_lt_add_of_four_point P.four_point hyΩ hxΩ huΩ hvΩ
      q.angle_at_point hyuv
    linarith
  have hyxv : hyperbolicComparisonAngle y x v < 2 * δ := by
    rw [hyperbolicComparisonAngle_swap]
    exact hyvx
  have h2δpi : 2 * δ ≤ Real.pi := by
    linarith [Real.two_le_pi]
  have hcosY : Real.cos (2 * δ) ≤
      Real.cos (hyperbolicComparisonAngle y v x) := by
    exact cos_anti_of_mem_Icc
      ⟨hyperbolicComparisonAngle_nonneg _ _ _,
        hyperbolicComparisonAngle_le_pi _ _ _⟩
      ⟨by positivity, h2δpi⟩ hyvx.le
  have hcos2 : 1 - 2 * δ ^ 2 ≤ Real.cos (2 * δ) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * δ)
    nlinarith
  have hyv := P.distance_bounds y hyV i (!side)
  have hxv := P.distance_bounds x hx i (!side)
  have hfdY := uniform_hyperbolic_finite_difference
    (x := y) (y := x) (z := v) ha haA hyv.1 hyv.2
    (by simpa [hyx] using ht) (by simpa [hyx] using htsmall)
  rw [hyx] at hfdY
  have hfdYUpper := (abs_le.mp hfdY).2
  have herror :
      hyperbolicFiniteDifferenceConstant a A * t ^ 2 ≤ δ ^ 2 * t :=
    finiteDifference_error_le ha ht.le htK
  have hawayLower :
      (1 - 3 * δ ^ 2) * t ≤ dist y v - dist x v := by
    have hcos : 1 - 2 * δ ^ 2 ≤
        Real.cos (hyperbolicComparisonAngle y v x) := hcos2.trans hcosY
    have hmul := mul_le_mul_of_nonneg_left hcos ht.le
    nlinarith
  have hawayUpper : dist y v - dist x v ≤ t := by
    have htri := dist_triangle y x v
    rw [hyx] at htri
    linarith
  have hfdX := uniform_hyperbolic_finite_difference
    (x := x) (y := y) (z := v) ha haA hxv.1 hxv.2
    (by simpa [hxy] using ht) (by simpa [hxy] using htsmall)
  rw [hxy] at hfdX
  have hfdXUpper := (abs_le.mp hfdX).2
  have hcosX :
      1 + Real.cos (hyperbolicComparisonAngle x v y) ≤ 4 * δ ^ 2 := by
    nlinarith
  have h4δzero : 0 ≤ 4 * δ := by positivity
  have h4δone : 4 * δ ≤ 1 := by linarith
  have hcos4gap : 4 * δ ^ 2 ≤ 1 - Real.cos (4 * δ) := by
    have := sq_div_four_le_one_sub_cos h4δzero h4δone
    nlinarith
  have htarget0 : 0 ≤ Real.pi - 4 * δ := by
    linarith [Real.two_le_pi]
  have htargetPi : Real.pi - 4 * δ ≤ Real.pi := by linarith
  have hcosTarget :
      Real.cos (hyperbolicComparisonAngle x v y) ≤
        Real.cos (Real.pi - 4 * δ) := by
    rw [Real.cos_pi_sub]
    linarith
  have hangleXLower :
      Real.pi - 4 * δ ≤ hyperbolicComparisonAngle x v y := by
    exact (Real.strictAntiOn_cos.le_iff_ge
      ⟨hyperbolicComparisonAngle_nonneg _ _ _,
        hyperbolicComparisonAngle_le_pi _ _ _⟩
      ⟨htarget0, htargetPi⟩).mp hcosTarget
  have hcross (j : Fin m) (hji : j ≠ i) :
      |dist y (P.anchor j false) - dist x (P.anchor j false)| ≤
        6 * δ * t := by
    let c : X := P.anchor j false
    have hcΩ : c ∈ P.region := P.anchor_mem_region j false
    have hivc : Real.pi / 2 - δ <
        hyperbolicComparisonAngle x v c := by
      simpa [v, PairedPacket.away] using
        P.cross_angle x hx (Ne.symm hji) (!side) false
    have hiuc : Real.pi / 2 - δ <
        hyperbolicComparisonAngle y u c := by
      simpa [u, PairedPacket.toward] using
        P.cross_angle y hyV (Ne.symm hji) side false
    have hxyv : Real.pi - 4 * δ ≤
        hyperbolicComparisonAngle x y v := by
      rw [hyperbolicComparisonAngle_swap]
      exact hangleXLower
    have hfourX := P.four_point x hxΩ v hvΩ c hcΩ y hyΩ
    have hangleXC :
        hyperbolicComparisonAngle x c y < Real.pi / 2 + 5 * δ := by
      linarith
    have hfourY := P.four_point y hyΩ x hxΩ u huΩ c hcΩ
    have hYXU : Real.pi - δ ≤ hyperbolicComparisonAngle y x u := by
      simpa [y, u, PairedPacket.toward] using q.angle_at_point
    have hangleYC :
        hyperbolicComparisonAngle y c x < Real.pi / 2 + 2 * δ := by
      linarith
    have hxc := P.distance_bounds x hx j false
    have hyc := P.distance_bounds y hyV j false
    have hfdC1 := uniform_hyperbolic_finite_difference
      (x := x) (y := y) (z := c) ha haA hxc.1 hxc.2
      (by simpa [hxy] using ht) (by simpa [hxy] using htsmall)
    rw [hxy] at hfdC1
    have hfdC1Upper := (abs_le.mp hfdC1).2
    have h5target0 : 0 ≤ Real.pi / 2 + 5 * δ := by positivity
    have h5targetPi : Real.pi / 2 + 5 * δ ≤ Real.pi := by
      linarith [Real.two_le_pi]
    have hcosC1 : Real.cos (Real.pi / 2 + 5 * δ) ≤
        Real.cos (hyperbolicComparisonAngle x c y) := by
      exact cos_anti_of_mem_Icc
        ⟨hyperbolicComparisonAngle_nonneg _ _ _,
          hyperbolicComparisonAngle_le_pi _ _ _⟩
        ⟨h5target0, h5targetPi⟩ hangleXC.le
    have hsin5 : Real.sin (5 * δ) ≤ 5 * δ :=
      Real.sin_le (by positivity)
    have hforward : dist y c - dist x c ≤ 6 * δ * t := by
      have hcosC1' : -(Real.sin (5 * δ)) ≤
          Real.cos (hyperbolicComparisonAngle x c y) := by
        rw [show Real.pi / 2 + 5 * δ = 5 * δ + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two] at hcosC1
        exact hcosC1
      have hmul := mul_le_mul_of_nonneg_left hcosC1' ht.le
      have hδsq : δ ^ 2 ≤ δ := by
        nlinarith only [hδ.le, hδsmall, sq_nonneg δ]
      have hsinMul := mul_le_mul_of_nonneg_right hsin5 ht.le
      have hsqMul := mul_le_mul_of_nonneg_right hδsq ht.le
      nlinarith only [hfdC1Upper, herror, hmul, hsinMul, hsqMul]
    have hfdC2 := uniform_hyperbolic_finite_difference
      (x := y) (y := x) (z := c) ha haA hyc.1 hyc.2
      (by simpa [hyx] using ht) (by simpa [hyx] using htsmall)
    rw [hyx] at hfdC2
    have hfdC2Upper := (abs_le.mp hfdC2).2
    have h2target0 : 0 ≤ Real.pi / 2 + 2 * δ := by positivity
    have h2targetPi : Real.pi / 2 + 2 * δ ≤ Real.pi := by
      linarith [Real.two_le_pi]
    have hcosC2 : Real.cos (Real.pi / 2 + 2 * δ) ≤
        Real.cos (hyperbolicComparisonAngle y c x) := by
      exact cos_anti_of_mem_Icc
        ⟨hyperbolicComparisonAngle_nonneg _ _ _,
          hyperbolicComparisonAngle_le_pi _ _ _⟩
        ⟨h2target0, h2targetPi⟩ hangleYC.le
    have hsin2 : Real.sin (2 * δ) ≤ 2 * δ :=
      Real.sin_le (by positivity)
    have hback : dist x c - dist y c ≤ 3 * δ * t := by
      have hcosC2' : -(Real.sin (2 * δ)) ≤
          Real.cos (hyperbolicComparisonAngle y c x) := by
        rw [show Real.pi / 2 + 2 * δ = 2 * δ + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two] at hcosC2
        exact hcosC2
      have hmul := mul_le_mul_of_nonneg_left hcosC2' ht.le
      have hδsq : δ ^ 2 ≤ δ := by
        nlinarith only [hδ.le, hδsmall, sq_nonneg δ]
      have hsinMul := mul_le_mul_of_nonneg_right hsin2 ht.le
      have hsqMul := mul_le_mul_of_nonneg_right hδsq ht.le
      nlinarith only [hfdC2Upper, herror, hmul, hsinMul, hsqMul]
    rw [abs_le]
    constructor
    · nlinarith only [hback, hδ.le, ht.le]
    · exact hforward
  exact ⟨⟨y, hyV, hxy,
    by simpa [y, u, PairedPacket.toward] using q.drop_lower,
    by simpa [y, u, PairedPacket.toward] using q.drop_upper,
    by simpa [v] using hawayLower,
    by simpa [v] using hawayUpper,
    hcross⟩⟩

end

end Poincare.Geometrization.Chapter04
