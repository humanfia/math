import Mathlib

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

/-- The relative angle of a nonzero vector against a rotating unit vector has
derivative equal to its angular speed minus one. Positive pairing chooses one
continuous arctangent branch. -/
lemma hasDerivAt_angleCorrection
    {p q a b : ℝ → ℝ} {t da db : ℝ}
    (hp : HasDerivAt p (-q t) t) (hq : HasDerivAt q (p t) t)
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t)
    (hunit : p t ^ 2 + q t ^ 2 = 1)
    (hpos : 0 < p t * a t + q t * b t) :
    HasDerivAt
      (fun s => Real.arctan ((p s * b s - q s * a s) /
        (p s * a s + q s * b s)))
      ((a t * db - b t * da) / (a t ^ 2 + b t ^ 2) - 1) t := by
  let P := p t * a t + q t * b t
  let Q := p t * b t - q t * a t
  let dP := -q t * a t + p t * da + (p t * b t + q t * db)
  let dQ := -q t * b t + p t * db - (p t * a t + q t * da)
  have hP : P ≠ 0 := ne_of_gt hpos
  have hN : a t ^ 2 + b t ^ 2 ≠ 0 := by
    intro hn
    have haz : a t = 0 := by nlinarith [sq_nonneg (b t)]
    have hbz : b t = 0 := by nlinarith [sq_nonneg (a t)]
    simp [haz, hbz] at hpos
  have hnorm : P ^ 2 + Q ^ 2 = a t ^ 2 + b t ^ 2 := by
    calc
      _ = (p t ^ 2 + q t ^ 2) * (a t ^ 2 + b t ^ 2) := by dsimp [P, Q]; ring
      _ = _ := by rw [hunit]; ring
  have hcross : dQ * P - Q * dP = a t * db - b t * da - (a t ^ 2 + b t ^ 2) := by
    calc
      _ = (p t ^ 2 + q t ^ 2) *
          (a t * db - b t * da - (a t ^ 2 + b t ^ 2)) := by dsimp [P, Q, dP, dQ]; ring
      _ = _ := by rw [hunit]; ring
  have hdenom : 1 + (Q / P) ^ 2 = (a t ^ 2 + b t ^ 2) / P ^ 2 := by
    field_simp
    nlinarith [hnorm]
  have hderiv := (((hp.mul hb).sub (hq.mul ha)).div
    ((hp.mul ha).add (hq.mul hb)) hP).arctan
  refine hderiv.congr_deriv ?_
  change 1 / (1 + (Q / P) ^ 2) * ((dQ * P - Q * dP) / P ^ 2) = _
  rw [hcross, hdenom]
  field_simp

/-- A smooth periodic vector having positive pairing with the standard rotating
unit vector turns once. This form applies to a positive definite symmetric
change of frame without choosing a global argument function. -/
theorem integral_angularSpeed_of_positive_pairing
    {a b : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (haend : a (2 * Real.pi) = a 0) (hbend : b (2 * Real.pi) = b 0)
    (hpos : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      0 < Real.cos t * a t + Real.sin t * b t) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      (a t * deriv b t - b t * deriv a t) / (a t ^ 2 + b t ^ 2)) = 2 * Real.pi := by
  let f := fun t => (a t * deriv b t - b t * deriv a t) / (a t ^ 2 + b t ^ 2)
  have hnorm : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), a t ^ 2 + b t ^ 2 ≠ 0 := by
    intro t ht hn
    have haz : a t = 0 := by nlinarith [sq_nonneg (b t)]
    have hbz : b t = 0 := by nlinarith [sq_nonneg (a t)]
    have := hpos t ht
    simp [haz, hbz] at this
  have hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)) :=
    ((ha.continuous.mul hb.continuous_deriv_one).sub
      (hb.continuous.mul ha.continuous_deriv_one)).continuousOn.div
      ((ha.continuous.pow 2).add (hb.continuous.pow 2)).continuousOn hnorm
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hfint : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    (by simpa only [uIcc_of_le hle] using hf : ContinuousOn f (uIcc 0 (2 * Real.pi))).intervalIntegrable
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s => Real.arctan ((Real.cos s * b s - Real.sin s * a s) /
        (Real.cos s * a s + Real.sin s * b s))) (f t - 1) t := by
    intro t ht
    exact hasDerivAt_angleCorrection (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)
      ((ha.differentiable (by norm_num)) t).hasDerivAt
      ((hb.differentiable (by norm_num)) t).hasDerivAt
      (Real.cos_sq_add_sin_sq t) (hpos t (by simpa only [uIcc_of_le hle] using ht))
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hfint.sub intervalIntegrable_const)
  simp only [haend, hbend, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero,
    Real.sin_zero, one_mul, zero_mul, sub_zero, add_zero, sub_self] at hI
  rw [intervalIntegral.integral_sub hfint intervalIntegrable_const] at hI
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hI
  change (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = _
  linarith

theorem integral_angularSpeed_of_tangent_pairing
    {a b : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (haend : a (2 * Real.pi) = a 0) (hbend : b (2 * Real.pi) = b 0)
    (hpos : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
      0 < -Real.sin t * a t + Real.cos t * b t) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      (a t * deriv b t - b t * deriv a t) / (a t ^ 2 + b t ^ 2)) = 2 * Real.pi := by
  have h := integral_angularSpeed_of_positive_pairing hb ha.neg hbend
    (show -a (2 * Real.pi) = -a 0 by rw [haend])
    (by intro t ht; simpa only [mul_neg, neg_mul, add_comm] using hpos t ht)
  convert h using 1
  apply intervalIntegral.integral_congr
  intro t ht
  have hd : deriv (fun x => -a x) t = -deriv a t :=
    (((ha.differentiable (by norm_num)) t).hasDerivAt.neg).deriv
  dsimp only
  rw [hd]
  simp only [neg_sq]
  congr 1 <;> ring

lemma positive_quadratic_of_principal_minors {A B C x y : ℝ}
    (hA : 0 < A) (hdet : 0 < A * C - B ^ 2) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr hy)
    simp only [hy, mul_zero, zero_pow two_ne_zero, add_zero]
    exact mul_pos hA (sq_pos_of_ne_zero hx)
  have hsq : 0 < (A * C - B ^ 2) * y ^ 2 :=
    mul_pos hdet (sq_pos_of_ne_zero hy)
  have hid : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) =
      (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by ring
  have hprod : 0 < A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hsq
  exact (mul_pos_iff_of_pos_left hA).mp hprod

/-- A symmetric positive definite frame on the parameter circle preserves its
total turning. The metric coefficients are allowed to vary around the circle. -/
theorem integral_angularSpeed_symmetric_frame
    {A B C : ℝ → ℝ} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hC : ContDiff ℝ 1 C) (hAe : A (2 * Real.pi) = A 0)
    (hBe : B (2 * Real.pi) = B 0) (hCe : C (2 * Real.pi) = C 0)
    (hAp : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < A t)
    (hdet : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < A t * C t - B t ^ 2) :
    let a := fun t => A t * (-Real.sin t) + B t * Real.cos t
    let b := fun t => B t * (-Real.sin t) + C t * Real.cos t
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      (a t * deriv b t - b t * deriv a t) / (a t ^ 2 + b t ^ 2)) = 2 * Real.pi := by
  dsimp only
  apply integral_angularSpeed_of_tangent_pairing
    ((hA.mul Real.contDiff_sin.neg).add (hB.mul Real.contDiff_cos))
    ((hB.mul Real.contDiff_sin.neg).add (hC.mul Real.contDiff_cos))
  · simp only [hAe, hBe, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  · simp only [hBe, hCe, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  · intro t ht
    have hxy : -Real.sin t ≠ 0 ∨ Real.cos t ≠ 0 := by
      by_contra! h
      have := Real.sin_sq_add_cos_sq t
      have hs : Real.sin t = 0 := neg_eq_zero.mp h.1
      simp [hs, h.2] at this
    have h := positive_quadratic_of_principal_minors (hAp t ht) (hdet t ht) hxy
    convert h using 1
    ring

/-- An explicit positive symmetric coframe for a two-dimensional metric, before
division by the common positive factor `sqrt (A + C + 2 * sqrt det)`. -/
theorem positive_symmetric_metric_frame {A B C : ℝ}
    (hA : 0 < A) (hdet : 0 < A * C - B ^ 2) :
    let s := Real.sqrt (A * C - B ^ 2)
    0 < A + C + 2 * s ∧ 0 < A + s ∧ 0 < (A + s) * (C + s) - B ^ 2 ∧
      ∀ x y : ℝ,
        ((A + s) * x + B * y) ^ 2 + (B * x + (C + s) * y) ^ 2 =
        (A + C + 2 * s) * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) := by
  dsimp only
  have hs : 0 < Real.sqrt (A * C - B ^ 2) := Real.sqrt_pos.mpr hdet
  have hsq := Real.sq_sqrt hdet.le
  have hAC : 0 < A * C := by nlinarith [sq_nonneg B]
  have hC : 0 < C := (mul_pos_iff_of_pos_left hA).mp hAC
  have htrace : 0 < A + C + 2 * Real.sqrt (A * C - B ^ 2) := by positivity
  refine ⟨htrace, by positivity, ?_, ?_⟩
  · have hid : (A + Real.sqrt (A * C - B ^ 2)) *
        (C + Real.sqrt (A * C - B ^ 2)) - B ^ 2 =
        Real.sqrt (A * C - B ^ 2) * (A + C + 2 * Real.sqrt (A * C - B ^ 2)) := by
      nlinarith [hsq]
    rw [hid]
    exact mul_pos hs htrace
  · intro x y
    linear_combination (x ^ 2 + y ^ 2) * hsq

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
