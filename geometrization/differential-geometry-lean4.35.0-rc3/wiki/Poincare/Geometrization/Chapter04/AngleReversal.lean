module

public import Poincare.Geometrization.Chapter04.LocalDistanceOpenness

@[expose] public section

/-!
# GC blueprint, Chapter 4: comparison-angle reversal

This file proves AC24.  It first establishes the elementary quantitative
inverse modulus for cosine on `[0, π]`, then applies AC19 at both endpoints
of a short side.  The four-point comparison inequality converts the two
single-anchor reversal estimates into the printed paired complement bounds.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- On the symmetric interval between `t` and `π-t`, sine is at least its
value at `t`. -/
theorem sin_le_sin_of_nonneg_of_le_of_le_pi_sub
    {t c : ℝ} (ht : 0 ≤ t) (htc : t ≤ c) (hct : c ≤ Real.pi - t) :
    Real.sin t ≤ Real.sin c := by
  have htHalf : t ≤ Real.pi / 2 := by linarith
  by_cases hcHalf : c ≤ Real.pi / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hcHalf htc
  · have hpcHalf : Real.pi - c ≤ Real.pi / 2 := by linarith
    have htpc : t ≤ Real.pi - c := by linarith
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hpcHalf htpc
    rwa [Real.sin_pi_sub] at h

/-- The first elementary cosine estimate in AC24. -/
theorem one_sub_cos_abs_sub_le_abs_cos_sub_cos
    {α β : ℝ} (hα : α ∈ Set.Icc 0 Real.pi)
    (hβ : β ∈ Set.Icc 0 Real.pi) :
    1 - Real.cos |α - β| ≤ |Real.cos α - Real.cos β| := by
  wlog hαβ : α ≤ β generalizing α β
  · have hβα : β ≤ α := le_of_not_ge hαβ
    have h := this hβ hα hβα
    simpa only [abs_sub_comm] using h
  have ht0 : 0 ≤ (β - α) / 2 := by linarith
  have htCenter : (β - α) / 2 ≤ (α + β) / 2 := by
    linarith [hα.1]
  have hCenterUpper : (α + β) / 2 ≤
      Real.pi - (β - α) / 2 := by
    linarith [hβ.2]
  have hsin := sin_le_sin_of_nonneg_of_le_of_le_pi_sub
    ht0 htCenter hCenterUpper
  have htPi : (β - α) / 2 ≤ Real.pi := by
    linarith [hα.1, hβ.2, Real.pi_pos]
  have hsinNonneg : 0 ≤ Real.sin ((β - α) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 htPi
  have hmul := mul_le_mul_of_nonneg_right hsin hsinNonneg
  have hcosOrder : Real.cos β ≤ Real.cos α :=
    cos_anti_of_mem_Icc hα hβ hαβ
  have habs : |α - β| = β - α := by
    rw [abs_of_nonpos (sub_nonpos.mpr hαβ)]
    ring
  have hcosDiff : Real.cos α - Real.cos β =
      2 * Real.sin ((α + β) / 2) * Real.sin ((β - α) / 2) := by
    rw [Real.cos_sub_cos]
    rw [show (α - β) / 2 = -((β - α) / 2) by ring, Real.sin_neg]
    ring
  have honeSub : 1 - Real.cos (β - α) =
      2 * Real.sin ((β - α) / 2) ^ 2 := by
    have h := Real.sin_sq_eq_half_sub ((β - α) / 2)
    rw [show 2 * ((β - α) / 2) = β - α by ring] at h
    nlinarith
  rw [habs, abs_of_nonneg (sub_nonneg.mpr hcosOrder), hcosDiff, honeSub]
  nlinarith

/-- The quantitative inverse modulus for cosine used in AC24. -/
theorem two_div_pi_sq_mul_sq_abs_sub_le_abs_cos_sub_cos
    {α β : ℝ} (hα : α ∈ Set.Icc 0 Real.pi)
    (hβ : β ∈ Set.Icc 0 Real.pi) :
    (2 / Real.pi ^ 2) * |α - β| ^ 2 ≤
      |Real.cos α - Real.cos β| := by
  have hd : |α - β| ≤ Real.pi := by
    rw [abs_le]
    constructor <;> linarith [hα.1, hα.2, hβ.1, hβ.2]
  have hcos := Real.cos_le_one_sub_mul_cos_sq
    (x := |α - β|) (by simpa only [abs_abs] using hd)
  have hlower : (2 / Real.pi ^ 2) * |α - β| ^ 2 ≤
      1 - Real.cos |α - β| := by
    linarith
  exact hlower.trans (one_sub_cos_abs_sub_le_abs_cos_sub_cos hα hβ)

/-- The error `ω = π√(Ks)` from AC24. -/
noncomputable def comparisonAngleReversalError (a A s : ℝ) : ℝ :=
  Real.pi * Real.sqrt (hyperbolicFiniteDifferenceConstant a A * s)

theorem comparisonAngleReversalError_nonneg (a A s : ℝ) :
    0 ≤ comparisonAngleReversalError a A s := by
  unfold comparisonAngleReversalError
  positivity

set_option maxHeartbeats 600000 in
/-- The endpoint-reversal estimate in the first part of AC24. -/
theorem comparisonAngle_reversal
    {X : Type*} [PseudoMetricSpace X] {x z u : X} {a A : ℝ}
    (ha : 0 < a) (haA : a ≤ A)
    (hs : 0 < dist x z)
    (hxu : a ≤ dist x u ∧ dist x u ≤ A)
    (hzu : a ≤ dist z u ∧ dist z u ≤ A)
    (hsmall : dist x z ≤ min 1 (a / 2)) :
    |hyperbolicComparisonAngle z u x +
        hyperbolicComparisonAngle x u z - Real.pi| ≤
      comparisonAngleReversalError a A (dist x z) := by
  let s : ℝ := dist x z
  let K : ℝ := hyperbolicFiniteDifferenceConstant a A
  let α : ℝ := hyperbolicComparisonAngle z u x
  let β : ℝ := hyperbolicComparisonAngle x u z
  have hsPos : 0 < s := by simpa only [s] using hs
  have hfdZ := uniform_hyperbolic_finite_difference
    (x := z) (y := x) (z := u) ha haA hzu.1 hzu.2
    (by simpa only [dist_comm] using hs)
    (by simpa only [dist_comm] using hsmall)
  rw [dist_comm z x] at hfdZ
  have hfdZ' :
      |dist x u - dist z u + s * Real.cos α| ≤ K * s ^ 2 := by
    simpa only [s, K, α] using hfdZ
  have hfdX := uniform_hyperbolic_finite_difference
    (x := x) (y := z) (z := u) ha haA hxu.1 hxu.2 hs hsmall
  have hfdX' :
      |dist z u - dist x u + s * Real.cos β| ≤ K * s ^ 2 := by
    simpa only [s, K, β] using hfdX
  have hscaled : |s * (Real.cos α + Real.cos β)| ≤ 2 * K * s ^ 2 := by
    calc
      |s * (Real.cos α + Real.cos β)| =
          |(dist x u - dist z u + s * Real.cos α) +
            (dist z u - dist x u + s * Real.cos β)| := by
        congr 1
        ring
      _ ≤ |dist x u - dist z u + s * Real.cos α| +
          |dist z u - dist x u + s * Real.cos β| := abs_add_le _ _
      _ ≤ K * s ^ 2 + K * s ^ 2 := add_le_add hfdZ' hfdX'
      _ = 2 * K * s ^ 2 := by ring
  have hcosSum : |Real.cos α + Real.cos β| ≤ 2 * K * s := by
    apply le_of_mul_le_mul_left (a := s) (b := |Real.cos α + Real.cos β|)
      (c := 2 * K * s) ?_ hsPos
    calc
      s * |Real.cos α + Real.cos β| =
          |s * (Real.cos α + Real.cos β)| := by
        rw [abs_mul, abs_of_pos hsPos]
      _ ≤ 2 * K * s ^ 2 := hscaled
      _ = s * (2 * K * s) := by ring
  have hαRange : α ∈ Set.Icc 0 Real.pi :=
    ⟨hyperbolicComparisonAngle_nonneg _ _ _,
      hyperbolicComparisonAngle_le_pi _ _ _⟩
  have hβRange : β ∈ Set.Icc 0 Real.pi :=
    ⟨hyperbolicComparisonAngle_nonneg _ _ _,
      hyperbolicComparisonAngle_le_pi _ _ _⟩
  have hcompRange : Real.pi - α ∈ Set.Icc 0 Real.pi := by
    exact ⟨sub_nonneg.mpr hαRange.2, sub_le_self _ hαRange.1⟩
  have htrig := two_div_pi_sq_mul_sq_abs_sub_le_abs_cos_sub_cos
    hβRange hcompRange
  have htrig' : (2 / Real.pi ^ 2) * |β - (Real.pi - α)| ^ 2 ≤
      |Real.cos α + Real.cos β| := by
    calc
      (2 / Real.pi ^ 2) * |β - (Real.pi - α)| ^ 2 ≤
          |Real.cos β - Real.cos (Real.pi - α)| := htrig
      _ = |Real.cos α + Real.cos β| := by
        rw [Real.cos_pi_sub]
        congr 1
        ring
  have hpiSq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hquad : |β - (Real.pi - α)| ^ 2 ≤ Real.pi ^ 2 * (K * s) := by
    apply le_of_mul_le_mul_left
      (a := 2 / Real.pi ^ 2)
      (b := |β - (Real.pi - α)| ^ 2)
      (c := Real.pi ^ 2 * (K * s)) ?_
      (div_pos (by norm_num : (0 : ℝ) < 2) hpiSq)
    calc
      (2 / Real.pi ^ 2) * |β - (Real.pi - α)| ^ 2 ≤
          |Real.cos α + Real.cos β| := htrig'
      _ ≤ 2 * K * s := hcosSum
      _ = (2 / Real.pi ^ 2) * (Real.pi ^ 2 * (K * s)) := by
        field_simp [Real.pi_ne_zero]
  have hKPos : 0 < K := by
    simpa only [K] using hyperbolicFiniteDifferenceConstant_pos ha
  have hKs : 0 ≤ K * s := (mul_pos hKPos hsPos).le
  have hroot : |β - (Real.pi - α)| ≤
      Real.pi * Real.sqrt (K * s) := by
    apply (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))).mp
    calc
      |β - (Real.pi - α)| ^ 2 ≤ Real.pi ^ 2 * (K * s) := hquad
      _ = (Real.pi * Real.sqrt (K * s)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hKs]
  simpa only [α, β, K, s, comparisonAngleReversalError,
    show β - (Real.pi - α) = α + β - Real.pi by ring] using hroot

/-- The paired complement bounds in the second part of AC24. -/
theorem comparisonAngle_complements
    {X : Type*} [MetricSpace X] {W : Set X}
    (hfour : HasFourPointLowerComparisonAtMinusOneOn W)
    {x z u v : X} (hx : x ∈ W) (hz : z ∈ W)
    (hu : u ∈ W) (hv : v ∈ W)
    {a A δ : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (hs : 0 < dist x z)
    (hxu : a ≤ dist x u ∧ dist x u ≤ A)
    (hzu : a ≤ dist z u ∧ dist z u ≤ A)
    (hxv : a ≤ dist x v ∧ dist x v ≤ A)
    (hzv : a ≤ dist z v ∧ dist z v ≤ A)
    (hsmall : dist x z ≤ min 1 (a / 2))
    (hoppositeX : Real.pi - δ < hyperbolicComparisonAngle x u v)
    (hoppositeZ : Real.pi - δ < hyperbolicComparisonAngle z u v) :
    Real.pi - δ -
        2 * comparisonAngleReversalError a A (dist x z) ≤
      hyperbolicComparisonAngle z u x +
        hyperbolicComparisonAngle z v x ∧
    hyperbolicComparisonAngle z u x +
        hyperbolicComparisonAngle z v x ≤ Real.pi + δ := by
  let ω : ℝ := comparisonAngleReversalError a A (dist x z)
  have hrevU := comparisonAngle_reversal ha haA hs hxu hzu hsmall
  have hrevV := comparisonAngle_reversal ha haA hs hxv hzv hsmall
  have hrevULower : -ω ≤
      hyperbolicComparisonAngle z u x +
        hyperbolicComparisonAngle x u z - Real.pi := by
    exact (abs_le.mp (by simpa only [ω] using hrevU)).1
  have hrevVLower : -ω ≤
      hyperbolicComparisonAngle z v x +
        hyperbolicComparisonAngle x v z - Real.pi := by
    exact (abs_le.mp (by simpa only [ω] using hrevV)).1
  have hfourX := hfour x hx u hu z hz v hv
  rw [hyperbolicComparisonAngle_swap x z v,
    hyperbolicComparisonAngle_swap x v u] at hfourX
  have hsumX : hyperbolicComparisonAngle x u z +
      hyperbolicComparisonAngle x v z ≤ Real.pi + δ := by
    linarith
  have hlower : Real.pi - δ - 2 * ω ≤
      hyperbolicComparisonAngle z u x +
        hyperbolicComparisonAngle z v x := by
    linarith
  have hfourZ := hfour z hz u hu x hx v hv
  rw [hyperbolicComparisonAngle_swap z x v,
    hyperbolicComparisonAngle_swap z v u] at hfourZ
  have hupper : hyperbolicComparisonAngle z u x +
      hyperbolicComparisonAngle z v x ≤ Real.pi + δ := by
    linarith
  exact ⟨by simpa only [ω] using hlower, hupper⟩

end

end Poincare.Geometrization.Chapter04
