module

public import Poincare.Geometrization.Chapter04.BalancedMidpoint

@[expose] public section

/-!
# GC blueprint, Chapter 4: quantitative rank increase

This file proves AC26.  It adjoins the two endpoints of a short segment to a
supplied paired packet at the balanced almost midpoint furnished by AC25.
The conclusion is deliberately pointwise: the common neighborhood needed by
the subsequent chart theorem is not asserted here.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- The coordinate-error fraction in AC26. -/
def rankIncreaseEpsilon (β : ℝ) : ℝ :=
  (β / (100 * Real.pi)) ^ 2

/-- The short scale `ℓ_β` in AC26. -/
def rankIncreaseScale (β a A : ℝ) : ℝ :=
  min 1 (min (a / 2)
    (rankIncreaseEpsilon β / hyperbolicFiniteDifferenceConstant a A))

/-- The angular error obtained by comparing the two equal-length finite
differences at the balanced midpoint. -/
def rankIncreaseSigma (β a A s : ℝ) : ℝ :=
  Real.pi * Real.sqrt
    (rankIncreaseEpsilon β + hyperbolicFiniteDifferenceConstant a A * s)

/-- The total cross-angle error budget appearing in the AC26 proof. -/
def rankIncreaseCrossError (δ β a A s : ℝ) : ℝ :=
  2 * δ + (3 / 2) * (β / 100) +
    4 * comparisonAngleReversalError a A s +
    (1 / 2) * rankIncreaseSigma β a A s

theorem rankIncreaseEpsilon_nonneg (β : ℝ) :
    0 ≤ rankIncreaseEpsilon β := by
  exact sq_nonneg _

theorem rankIncreaseScale_le_one (β a A : ℝ) :
    rankIncreaseScale β a A ≤ 1 := by
  exact min_le_left _ _

theorem rankIncreaseScale_le_half_anchor (β a A : ℝ) :
    rankIncreaseScale β a A ≤ a / 2 := by
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem rankIncreaseScale_le_epsilon_div (β a A : ℝ) :
    rankIncreaseScale β a A ≤
      rankIncreaseEpsilon β / hyperbolicFiniteDifferenceConstant a A := by
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- The elementary inverse-cosine modulus used after the two AC19
finite-difference estimates are subtracted. -/
theorem angleDifference_le_pi_mul_sqrt
    {α α' q : ℝ}
    (hα : α ∈ Set.Icc 0 Real.pi) (hα' : α' ∈ Set.Icc 0 Real.pi)
    (hq : 0 ≤ q)
    (hcos : |Real.cos α - Real.cos α'| ≤ 2 * q) :
    |α - α'| ≤ Real.pi * Real.sqrt q := by
  have htrig := two_div_pi_sq_mul_sq_abs_sub_le_abs_cos_sub_cos hα hα'
  have hpiSq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hquad : |α - α'| ^ 2 ≤ Real.pi ^ 2 * q := by
    apply le_of_mul_le_mul_left
      (a := 2 / Real.pi ^ 2)
      (b := |α - α'| ^ 2)
      (c := Real.pi ^ 2 * q) ?_
      (div_pos (by norm_num : (0 : ℝ) < 2) hpiSq)
    calc
      (2 / Real.pi ^ 2) * |α - α'| ^ 2 ≤
          |Real.cos α - Real.cos α'| := htrig
      _ ≤ 2 * q := hcos
      _ = (2 / Real.pi ^ 2) * (Real.pi ^ 2 * q) := by
        field_simp [Real.pi_ne_zero]
  apply (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))).mp
  calc
    |α - α'| ^ 2 ≤ Real.pi ^ 2 * q := hquad
    _ = (Real.pi * Real.sqrt q) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq]

/-- Numerical budget from the last paragraph of AC26. -/
theorem rankIncreaseCrossError_lt
    {δ β a A s : ℝ} (hβ : 0 < β) (_hδ : 0 ≤ δ)
    (hδβ : δ ≤ β / 100)
    (_hKs0 : 0 ≤ hyperbolicFiniteDifferenceConstant a A * s)
    (hKs : hyperbolicFiniteDifferenceConstant a A * s ≤
      rankIncreaseEpsilon β) :
    rankIncreaseCrossError δ β a A s < β / 10 := by
  let ε := rankIncreaseEpsilon β
  let K := hyperbolicFiniteDifferenceConstant a A
  let ω := comparisonAngleReversalError a A s
  let σ := rankIncreaseSigma β a A s
  have hfrac : 0 < β / (100 * Real.pi) := by positivity
  have hsqrtε : Real.sqrt ε = β / (100 * Real.pi) := by
    dsimp only [ε, rankIncreaseEpsilon]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hfrac]
  have hrootKs : Real.sqrt (K * s) ≤ Real.sqrt ε := by
    apply Real.sqrt_le_sqrt
    simpa only [K, ε] using hKs
  have hω : ω ≤ β / 100 := by
    calc
      ω = Real.pi * Real.sqrt (K * s) := by
        rfl
      _ ≤ Real.pi * Real.sqrt ε :=
        mul_le_mul_of_nonneg_left hrootKs Real.pi_pos.le
      _ = β / 100 := by
        rw [hsqrtε]
        field_simp [Real.pi_ne_zero]
  have hsum : ε + K * s ≤ 2 * ε := by
    simpa only [ε, K, two_mul, add_comm] using
      add_le_add_left hKs (rankIncreaseEpsilon β)
  have hrootSum : Real.sqrt (ε + K * s) ≤ Real.sqrt (2 * ε) :=
    Real.sqrt_le_sqrt hsum
  have hsqrtTwo : Real.sqrt 2 < 2 := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hroot0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have hrootTwoEps : Real.sqrt (2 * ε) =
      Real.sqrt 2 * (β / (100 * Real.pi)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hsqrtε]
  have hσ : σ < β / 50 := by
    have hσle : σ ≤
        Real.pi * (Real.sqrt 2 * (β / (100 * Real.pi))) := by
      dsimp only [σ, rankIncreaseSigma]
      change Real.pi * Real.sqrt (ε + K * s) ≤ _
      rw [← hrootTwoEps]
      exact mul_le_mul_of_nonneg_left hrootSum Real.pi_pos.le
    have hstrict :
        Real.pi * (Real.sqrt 2 * (β / (100 * Real.pi))) < β / 50 := by
      have hmul := mul_lt_mul_of_pos_right hsqrtTwo hβ
      field_simp [Real.pi_ne_zero] at hmul ⊢
      nlinarith [Real.pi_pos]
    exact hσle.trans_lt hstrict
  dsimp only [rankIncreaseCrossError, ω, σ]
  nlinarith

/-- The two anchors adjoined in AC26, with `false` selecting the left
endpoint and `true` the right endpoint. -/
def addedPairAnchor {X : Type*} (x y : X) (side : Bool) : X :=
  if side then y else x

/-- The exact pointwise rank-`m+1` conclusion of AC26.  The old rank-`m`
packet is retained, and the fields certify that adjoining `(x,y)` gives all
opposite- and cross-angle inequalities of quality `β` at `point`. -/
structure RankIncreasedPacketAt
    {X : Type*} [MetricSpace X] {m : ℕ} {δ a A : ℝ}
    (P : PairedPacket X m δ a A) (β : ℝ) (x y : X) where
  point : X
  point_mem_domain : point ∈ P.domain
  left_mem_region : x ∈ P.region
  right_mem_region : y ∈ P.region
  new_anchors_ne : x ≠ y
  left_ne_old : ∀ i side, x ≠ P.anchor i side
  right_ne_old : ∀ i side, y ≠ P.anchor i side
  balanced : dist x point = dist y point
  distance_upper : dist x point < 3 * dist x y / 4
  old_opposite_angle : ∀ i,
    Real.pi - β <
      hyperbolicComparisonAngle point (P.anchor i false) (P.anchor i true)
  old_cross_angle : ∀ {i j}, i ≠ j → ∀ side₁ side₂,
    Real.pi / 2 - β <
      hyperbolicComparisonAngle point (P.anchor i side₁) (P.anchor j side₂)
  new_opposite_angle :
    Real.pi - β < hyperbolicComparisonAngle point x y
  new_cross_angle : ∀ i oldSide newSide,
    Real.pi / 2 - β <
      hyperbolicComparisonAngle point (P.anchor i oldSide)
        (addedPairAnchor x y newSide)

namespace RankIncreasedPacketAt

theorem point_mem_region
    {X : Type*} [MetricSpace X] {m : ℕ} {δ β a A : ℝ}
    {P : PairedPacket X m δ a A} {x y : X}
    (Q : RankIncreasedPacketAt P β x y) : Q.point ∈ P.region :=
  P.domain_subset_region Q.point_mem_domain

end RankIncreasedPacketAt

set_option maxHeartbeats 1200000 in
/-- **AC26, quantitative rank increase at an almost midpoint.** -/
theorem quantitative_rank_increase_at_almostMidpoint
    {X : Type*} [MetricSpace X] {m : ℕ}
    {δ β a A : ℝ}
    (hm : 1 ≤ m)
    (hβ : 0 < β)
    (hβsmall : β ≤ 1 / (200 * ((m : ℝ) + 1)))
    (hδ : 0 < δ) (hδβ : δ ≤ β / 100)
    (ha : 0 < a) (haA : a ≤ A)
    (P : PairedPacket X m δ a A)
    (hX : IsMetricLengthSpace X)
    {x y : X} (hx : x ∈ P.domain) (hy : y ∈ P.domain)
    (hLpos : 0 < dist x y)
    (hLscale : dist x y ≤ rankIncreaseScale β a A)
    (hball : Metric.closedBall x (dist x y) ⊆ P.domain)
    (hcoord : ∀ i : Fin m,
      |dist x (P.anchor i false) - dist y (P.anchor i false)| ≤
        rankIncreaseEpsilon β * dist x y) :
    Nonempty (RankIncreasedPacketAt P β x y) := by
  let L := dist x y
  let ε := rankIncreaseEpsilon β
  let K := hyperbolicFiniteDifferenceConstant a A
  let τ := β / 100
  have hmReal : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : 0 < 200 * ((m : ℝ) + 1) := by positivity
  have hβone : β ≤ 1 := by
    calc
      β ≤ 1 / (200 * ((m : ℝ) + 1)) := hβsmall
      _ ≤ 1 := by
        apply (div_le_iff₀ hden).2
        nlinarith
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hτone : τ ≤ 1 := by dsimp only [τ]; linarith
  have hK : 0 < K := by
    simpa only [K] using hyperbolicFiniteDifferenceConstant_pos ha
  have hε : 0 ≤ ε := by
    simpa only [ε] using rankIncreaseEpsilon_nonneg β
  have hLOne : L ≤ 1 := by
    exact hLscale.trans (rankIncreaseScale_le_one β a A)
  have hLHalf : L ≤ a / 2 := by
    exact hLscale.trans (rankIncreaseScale_le_half_anchor β a A)
  have hLEps : L ≤ ε / K := by
    simpa only [ε, K] using
      hLscale.trans (rankIncreaseScale_le_epsilon_div β a A)
  have hKL : K * L ≤ ε := by
    have h := (le_div_iff₀ hK).mp hLEps
    nlinarith
  obtain ⟨z, s, hxz, hyz, hsLower, hsNu, hsThree, hxyAngle⟩ :=
    exists_balancedAlmostMidpoint hX hLpos hLOne hτ hτone
  have hsPos : 0 < s := lt_of_lt_of_le (half_pos hLpos) (by
    simpa only [L] using hsLower)
  have hsL : s ≤ L := by
    have hsThree' : s < 3 * L / 4 := by
      simpa only [L] using hsNu.trans_le hsThree
    linarith
  have hzx : dist z x = s := by simpa only [dist_comm] using hxz
  have hzy : dist z y = s := by simpa only [dist_comm] using hyz
  have hz : z ∈ P.domain := by
    apply hball
    rw [Metric.mem_closedBall]
    simpa only [L, hzx] using hsL
  have hxRegion : x ∈ P.region := P.domain_subset_region hx
  have hyRegion : y ∈ P.region := P.domain_subset_region hy
  have hzRegion : z ∈ P.region := P.domain_subset_region hz
  have hsmallS : s ≤ min 1 (a / 2) := by
    exact le_min (hsL.trans hLOne) (hsL.trans hLHalf)
  have hKs0 : 0 ≤ K * s := (mul_pos hK hsPos).le
  have hKs : K * s ≤ ε := (mul_le_mul_of_nonneg_left hsL hK.le).trans hKL
  have hδltβ : δ < β := lt_of_le_of_lt hδβ (by
    have := hβ
    nlinarith)
  have hτltβ : τ < β := by dsimp only [τ]; nlinarith
  have hangleDiff (i : Fin m) :
      |hyperbolicComparisonAngle z (P.anchor i false) x -
          hyperbolicComparisonAngle z (P.anchor i false) y| ≤
        rankIncreaseSigma β a A s := by
    let u := P.anchor i false
    let α := hyperbolicComparisonAngle z u x
    let α' := hyperbolicComparisonAngle z u y
    have hzu := P.distance_bounds z hz i false
    have hfdX := uniform_hyperbolic_finite_difference
      (x := z) (y := x) (z := u) ha haA hzu.1 hzu.2
      (by simpa only [hzx] using hsPos) (by simpa only [hzx] using hsmallS)
    have hfdX' :
        |dist x u - dist z u + s * Real.cos α| ≤ K * s ^ 2 := by
      simpa only [u, α, hzx, K] using hfdX
    have hfdY := uniform_hyperbolic_finite_difference
      (x := z) (y := y) (z := u) ha haA hzu.1 hzu.2
      (by simpa only [hzy] using hsPos) (by simpa only [hzy] using hsmallS)
    have hfdY' :
        |dist y u - dist z u + s * Real.cos α'| ≤ K * s ^ 2 := by
      simpa only [u, α', hzy, K] using hfdY
    have hcoord' : |dist x u - dist y u| ≤ ε * L := by
      simpa only [u, ε, L] using hcoord i
    have hscaled :
        |s * (Real.cos α - Real.cos α')| ≤
          2 * K * s ^ 2 + ε * L := by
      calc
        |s * (Real.cos α - Real.cos α')| =
            |(dist x u - dist z u + s * Real.cos α) -
              (dist y u - dist z u + s * Real.cos α') -
              (dist x u - dist y u)| := by
          congr 1
          ring
        _ ≤ |(dist x u - dist z u + s * Real.cos α) -
              (dist y u - dist z u + s * Real.cos α')| +
              |dist x u - dist y u| := by
          simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
            ((dist x u - dist z u + s * Real.cos α) -
              (dist y u - dist z u + s * Real.cos α')) 0
            (dist x u - dist y u)
        _ ≤ (|dist x u - dist z u + s * Real.cos α| +
              |dist y u - dist z u + s * Real.cos α'|) +
              |dist x u - dist y u| := by
          gcongr
          simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le
            (dist x u - dist z u + s * Real.cos α) 0
            (dist y u - dist z u + s * Real.cos α')
        _ ≤ (K * s ^ 2 + K * s ^ 2) + ε * L :=
          add_le_add (add_le_add hfdX' hfdY') hcoord'
        _ = 2 * K * s ^ 2 + ε * L := by ring
    have hLtwoS : L ≤ 2 * s := by
      simpa only [L] using (show dist x y / 2 ≤ s from hsLower)
        |> fun h ↦ by linarith
    have hscaled' :
        |s * (Real.cos α - Real.cos α')| ≤
          s * (2 * (ε + K * s)) := by
      calc
        |s * (Real.cos α - Real.cos α')| ≤
            2 * K * s ^ 2 + ε * L := hscaled
        _ ≤ 2 * K * s ^ 2 + ε * (2 * s) := by
          gcongr
        _ = s * (2 * (ε + K * s)) := by ring
    have hcos : |Real.cos α - Real.cos α'| ≤ 2 * (ε + K * s) := by
      apply le_of_mul_le_mul_left
        (a := s) (b := |Real.cos α - Real.cos α'|)
        (c := 2 * (ε + K * s)) ?_ hsPos
      have h := hscaled'
      rw [abs_mul, abs_of_pos hsPos] at h
      exact h
    have hαRange : α ∈ Set.Icc 0 Real.pi :=
      ⟨hyperbolicComparisonAngle_nonneg _ _ _,
        hyperbolicComparisonAngle_le_pi _ _ _⟩
    have hα'Range : α' ∈ Set.Icc 0 Real.pi :=
      ⟨hyperbolicComparisonAngle_nonneg _ _ _,
        hyperbolicComparisonAngle_le_pi _ _ _⟩
    have hq : 0 ≤ ε + K * s := add_nonneg hε hKs0
    simpa only [α, α', ε, K, rankIncreaseSigma] using
      angleDifference_le_pi_mul_sqrt hαRange hα'Range hq hcos
  have hnewCross (i : Fin m) : ∀ oldSide newSide,
      Real.pi / 2 - β <
        hyperbolicComparisonAngle z (P.anchor i oldSide)
          (addedPairAnchor x y newSide) := by
    let u := P.anchor i false
    let v := P.anchor i true
    let α := hyperbolicComparisonAngle z u x
    let α' := hyperbolicComparisonAngle z u y
    let γ := hyperbolicComparisonAngle z v x
    let γ' := hyperbolicComparisonAngle z v y
    let σ := rankIncreaseSigma β a A s
    let ω := comparisonAngleReversalError a A s
    let H := (τ + σ) / 2
    let D := δ + 2 * ω
    let E := rankIncreaseCrossError δ β a A s
    have huRegion : u ∈ P.region := P.anchor_mem_region i false
    have hvRegion : v ∈ P.region := P.anchor_mem_region i true
    have hdiff : |α - α'| ≤ σ := by
      simpa only [α, α', σ, u] using hangleDiff i
    have hdiffLower : -σ ≤ α - α' := (abs_le.mp hdiff).1
    have hdiffUpper : α - α' ≤ σ := (abs_le.mp hdiff).2
    have hfourU := P.four_point z hzRegion u huRegion x hxRegion y hyRegion
    rw [hyperbolicComparisonAngle_swap z y u] at hfourU
    have hsumU : α + α' ≤ Real.pi + τ := by
      dsimp only [α, α', u]
      linarith
    have hαUpper : α ≤ Real.pi / 2 + H := by
      dsimp only [H]
      linarith
    have hα'Upper : α' ≤ Real.pi / 2 + H := by
      dsimp only [H]
      linarith
    have hcompX := comparisonAngle_complements
      (X := X) (W := P.region) P.four_point
      hxRegion hzRegion huRegion hvRegion ha haA
      (by simpa only [hxz] using hsPos)
      (P.distance_bounds x hx i false)
      (P.distance_bounds z hz i false)
      (P.distance_bounds x hx i true)
      (P.distance_bounds z hz i true)
      (by simpa only [hxz] using hsmallS)
      (P.opposite_angle x hx i) (P.opposite_angle z hz i)
    have hcompXLower : Real.pi - δ - 2 * ω ≤ α + γ := by
      simpa only [ω, hxz, α, γ, u, v] using hcompX.1
    have hcompY := comparisonAngle_complements
      (X := X) (W := P.region) P.four_point
      hyRegion hzRegion huRegion hvRegion ha haA
      (by simpa only [hyz] using hsPos)
      (P.distance_bounds y hy i false)
      (P.distance_bounds z hz i false)
      (P.distance_bounds y hy i true)
      (P.distance_bounds z hz i true)
      (by simpa only [hyz] using hsmallS)
      (P.opposite_angle y hy i) (P.opposite_angle z hz i)
    have hcompYLower : Real.pi - δ - 2 * ω ≤ α' + γ' := by
      simpa only [ω, hyz, α', γ', u, v] using hcompY.1
    have hγLower : Real.pi / 2 - D - H ≤ γ := by
      dsimp only [D]
      linarith
    have hγ'Lower : Real.pi / 2 - D - H ≤ γ' := by
      dsimp only [D]
      linarith
    have hfourV := P.four_point z hzRegion v hvRegion x hxRegion y hyRegion
    rw [hyperbolicComparisonAngle_swap z y v] at hfourV
    have hsumV : γ + γ' ≤ Real.pi + τ := by
      dsimp only [γ, γ', v]
      linarith
    have hγUpper : γ ≤ Real.pi / 2 + τ + D + H := by linarith
    have hγ'Upper : γ' ≤ Real.pi / 2 + τ + D + H := by linarith
    have hαLower : Real.pi / 2 - τ - 2 * D - H ≤ α := by
      dsimp only [D]
      linarith
    have hα'Lower : Real.pi / 2 - τ - 2 * D - H ≤ α' := by
      dsimp only [D]
      linarith
    have hω0 : 0 ≤ ω := comparisonAngleReversalError_nonneg a A s
    have hσ0 : 0 ≤ σ := by
      dsimp only [σ, rankIncreaseSigma]
      positivity
    have hE : E < β / 10 := by
      simpa only [E, K, ε] using
        rankIncreaseCrossError_lt hβ hδ.le hδβ hKs0 hKs
    have hEform : E =
        2 * δ + (3 / 2) * τ + 4 * ω + (1 / 2) * σ := by
      rfl
    have hαLowerE : Real.pi / 2 - E ≤ α := by
      rw [hEform]
      dsimp only [D, H] at hαLower
      linarith
    have hα'LowerE : Real.pi / 2 - E ≤ α' := by
      rw [hEform]
      dsimp only [D, H] at hα'Lower
      linarith
    have hγLowerE : Real.pi / 2 - E ≤ γ := by
      rw [hEform]
      dsimp only [D, H] at hγLower
      linarith
    have hγ'LowerE : Real.pi / 2 - E ≤ γ' := by
      rw [hEform]
      dsimp only [D, H] at hγ'Lower
      linarith
    have hcrossLower : Real.pi / 2 - β < Real.pi / 2 - E := by
      nlinarith
    intro oldSide newSide
    cases oldSide <;> cases newSide
    · simpa only [addedPairAnchor, Bool.false_eq_true, ↓reduceIte, α, u] using
        hcrossLower.trans_le hαLowerE
    · simpa only [addedPairAnchor, ↓reduceIte, α', u] using
        hcrossLower.trans_le hα'LowerE
    · simpa only [addedPairAnchor, Bool.false_eq_true, ↓reduceIte, γ, v] using
        hcrossLower.trans_le hγLowerE
    · simpa only [addedPairAnchor, ↓reduceIte, γ', v] using
        hcrossLower.trans_le hγ'LowerE
  refine ⟨{
    point := z
    point_mem_domain := hz
    left_mem_region := hxRegion
    right_mem_region := hyRegion
    new_anchors_ne := ?_
    left_ne_old := ?_
    right_ne_old := ?_
    balanced := ?_
    distance_upper := ?_
    old_opposite_angle := ?_
    old_cross_angle := ?_
    new_opposite_angle := ?_
    new_cross_angle := hnewCross }⟩
  · intro hxyEq
    rw [hxyEq, dist_self] at hLpos
    exact lt_irrefl 0 hLpos
  · intro i side hEq
    have hb := (P.distance_bounds x hx i side).1
    rw [hEq, dist_self] at hb
    linarith
  · intro i side hEq
    have hb := (P.distance_bounds y hy i side).1
    rw [hEq, dist_self] at hb
    linarith
  · rw [hxz, hyz]
  · rw [hxz]
    simpa only [L] using hsNu.trans_le hsThree
  · intro i
    have h := P.opposite_angle z hz i
    linarith
  · intro i j hij side₁ side₂
    have h := P.cross_angle z hz hij side₁ side₂
    linarith
  · linarith

end

end Poincare.Geometrization.Chapter04
