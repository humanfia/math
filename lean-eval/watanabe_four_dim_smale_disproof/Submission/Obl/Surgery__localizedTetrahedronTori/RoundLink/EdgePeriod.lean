-- Adapted from LOT o012/x0027, fe75cf2, Submission/Obl/Surgery__nonzeroClutchedTetrahedronIntegral/EdgePeriod.lean.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The unit meridian integral

After integrating out the azimuth of the round two-sphere, the remaining angular
integral uses the meridian phase and the sphere coordinate measured from its
north pole. Both one-dimensional primitives are regular throughout their
integration intervals.
-/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink

open Real MeasureTheory
open scoped Interval

noncomputable section

private def chordSquared (s θ : ℝ) := 1 + 2 * s * (1 + Real.cos θ)

private theorem chordSquared_pos {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : 0 < chordSquared s θ := by
  dsimp only [chordSquared]
  have hc : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  positivity

private def ellipsePrimitive (u v θ : ℝ) := θ - 2 * Real.arctan (u * sin θ / (v + u * cos θ))

/-- Unwrap the polar angle of an ellipse using an arctangent with a positive denominator. -/
private theorem ellipsePrimitive_deriv (u v θ : ℝ) (hden : 0 < v + u * cos θ) :
    HasDerivAt (ellipsePrimitive u v)
      ((v ^ 2 - u ^ 2) / (v ^ 2 + u ^ 2 + 2 * v * u * cos θ)) θ := by
  have hp : (v + u * cos θ) ^ 2 + (u * sin θ) ^ 2 = v ^ 2 + u ^ 2 + 2 * v * u * cos θ := by
    linear_combination u ^ 2 * (Real.sin_sq_add_cos_sq θ)
  have hpos : 0 < v ^ 2 + u ^ 2 + 2 * v * u * cos θ := hp ▸ by positivity
  have hd := (((Real.hasDerivAt_sin θ).const_mul u).div
    (((Real.hasDerivAt_cos θ).const_mul u).const_add v) hden.ne')
  have ha := (Real.hasDerivAt_arctan _).comp θ hd
  apply ((hasDerivAt_id θ).sub (ha.const_mul 2)).congr_deriv
  let X := v + u * cos θ
  let Y := u * sin θ
  let Q := v ^ 2 + u ^ 2 + 2 * v * u * cos θ
  have hX : X ≠ 0 := hden.ne'
  have hQ : Q ≠ 0 := hpos.ne'
  have hsum : X ^ 2 + Y ^ 2 = Q := hp
  have hfrac : 1 + (Y/X)^2 = Q / X^2 := by
    rw [← hsum]
    field_simp
  change 1 - 2 * (1 / (1 + (Y / X)^2) * ((u * cos θ * X - Y * (u * -sin θ)) / X^2)) =
    (v^2 - u^2) / Q
  rw [hfrac]
  field_simp [hX,hQ]
  dsimp only [X,Y,Q]
  linear_combination -2 * u ^ 2 * (Real.sin_sq_add_cos_sq θ)

private def denominatorRoot (s : ℝ) := √(1 + 4 * s)

private def meridianPrimitive (s θ : ℝ) :=
  ellipsePrimitive (denominatorRoot s - 1) (denominatorRoot s + 1) θ / denominatorRoot s

private theorem meridianPrimitive_deriv {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    HasDerivAt (meridianPrimitive s) (1 / chordSquared s θ) θ := by
  let d := denominatorRoot s
  have hr : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hsqr : d ^ 2 = 1 + 4 * s := Real.sq_sqrt (by positivity)
  have hd : 1 ≤ d := by nlinarith
  have hden : 0 < d + 1 + (d - 1) * cos θ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1 + cos θ by linarith [neg_one_le_cos θ])]
  have hq : (d + 1) ^ 2 + (d - 1) ^ 2 + 2 * (d + 1) * (d - 1) * cos θ =
      4 * chordSquared s θ := by
    dsimp only [chordSquared]
    linear_combination (2 + 2 * cos θ) * hsqr
  apply ((ellipsePrimitive_deriv _ _ θ hden).div_const d).congr_deriv
  rw [hq]
  field_simp [hr.ne', (chordSquared_pos hs θ).ne']
  ring

def edgeSection (s θ : ℝ) : ℝ := (1 - s * (1 + cos θ)) / chordSquared s θ ^ 2

private theorem edgeSection_primitive {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    HasDerivAt (fun x ↦ (1+s)/(1+4*s) * meridianPrimitive s x -
      (3*s/(1+4*s)) * (sin x / chordSquared s x)) (edgeSection s θ) θ := by
  have hq' : HasDerivAt (chordSquared s) ((2*s) * (-sin θ)) θ :=
    (((Real.hasDerivAt_cos θ).const_add 1).const_mul (2*s)).const_add 1
  have hD := (Real.hasDerivAt_sin θ).div hq' (chordSquared_pos hs θ).ne'
  apply (((meridianPrimitive_deriv hs θ).const_mul _).sub (hD.const_mul _)).congr_deriv
  dsimp only [edgeSection]
  field_simp [(chordSquared_pos hs θ).ne', (by positivity : (1+4*s) ≠ 0)]
  dsimp only [chordSquared]
  linear_combination -6 * s ^ 2 * (Real.sin_sq_add_cos_sq θ)

/-- The angular mean of the meridian coefficient at latitude s. -/
def sectionMean (s : ℝ) := (1+s) / ((1+4*s) * √(1+4*s))

/-- A periodic primitive of the phase-dependent part. Writing it in the
circle coordinates (c,u) removes the choice of a meridian angle. -/
def phasePrimitive (s c u : ℝ) : ℝ :=
  let d := √(1+4*s)
  (-2) * sectionMean s * arctan ((d-1)*u / (d+1+(d-1)*c)) -
    3*s/(1+4*s) * (u / (1+2*s*(1+c)))

theorem phasePrimitive_deriv {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) :
    HasDerivAt (fun t ↦ phasePrimitive s (cos t) (sin t)) (edgeSection s θ - sectionMean s) θ := by
  have h := (edgeSection_primitive hs θ).sub ((hasDerivAt_id θ).const_mul (sectionMean s))
  rw [mul_one] at h
  convert h using 1
  funext t
  dsimp [phasePrimitive, sectionMean, meridianPrimitive, ellipsePrimitive, denominatorRoot,
    chordSquared]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Dividing the latitude primitive by the squared radius of its parallel
gives a smooth coefficient at both poles of the two-sphere. -/
def polePrimitive (s : ℝ) := (√(1+4*s)+2) / (√(1+4*s) * (√(1+4*s)+1) * (√(1+4*s)+3))

private theorem polePrimitive_identity {s : ℝ} (h : 0 < 1+4*s) :
    s*(2-s)*polePrimitive s = (s-1/2)/(2*√(1+4*s)) + (1-s)/4 := by
  let d := √(1+4*s)
  have hpos : 0 < d := sqrt_pos.mpr h
  have hs : s = (d^2-1)/4 := by
    have hd : d^2 = 1+4*s := sq_sqrt h.le
    linarith
  change s*(2-s)*((d+2)/(d*(d+1)*(d+3))) = (s-1/2)/(2*d) + (1-s)/4
  rw [hs]
  field_simp
  ring

theorem polePrimitive_deriv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t ↦ t * (2-t) * polePrimitive t) (sectionMean s - 1/4) s := by
  have hpos : 0 < 1+4*s := by positivity
  have hroot := sqrt_pos.mpr hpos
  have hd := (hasDerivAt_sqrt hpos.ne').comp s (((hasDerivAt_id s).const_mul 4).const_add 1)
  have he := (((hasDerivAt_id s).sub_const (1/2)).div (hd.const_mul 2)
    (mul_ne_zero (by norm_num) hroot.ne')).add (((hasDerivAt_id s).const_sub 1).div_const 4)
  have hf : (fun t ↦ t*(2-t)*polePrimitive t) =ᶠ[nhds s]
      fun t ↦ (t-1/2)/(2*√(1+4*t)) + (1-t)/4 := by
    have hc : Continuous (fun t : ℝ ↦ 1+4*t) := by fun_prop
    filter_upwards [hc.continuousAt (Ioi_mem_nhds hpos)] with t ht using polePrimitive_identity ht
  apply (he.congr_of_eventuallyEq hf).congr_deriv
  dsimp [sectionMean]
  field_simp [hpos.ne', hroot.ne']
  linear_combination (32*s - 16) * (sq_sqrt hpos.le)

theorem integral_edgeSection {s : ℝ} (hs : 0 ≤ s) :
    (∫ θ in (0:ℝ)..2*π, edgeSection s θ) =
      2 * π * (1+s) / ((1+4*s) * √(1+4*s)) := by
  have hc : Continuous (edgeSection s) := by
    change Continuous (fun θ : ℝ ↦ (1 - s * (1 + cos θ)) / chordSquared s θ ^ 2)
    apply Continuous.div (by fun_prop) _ (fun θ ↦ pow_ne_zero _ (chordSquared_pos hs θ).ne')
    dsimp only [chordSquared]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ edgeSection_primitive hs θ)
    (hc.intervalIntegrable _ _)]
  simp [meridianPrimitive, denominatorRoot, ellipsePrimitive, Real.sin_two_pi, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The azimuth contributes 2π, and the normalization of a three-sphere is 2π². -/
theorem round_meridian_period :
    (∫ s in (0:ℝ)..2, (1 / π) * ∫ θ in (0:ℝ)..2*π, edgeSection s θ) = 1 := by
  let f (s : ℝ) := (s - 1/2) / √(1+4*s)
  let h (s : ℝ) := 2 * (1+s) / ((1+4*s) * √(1+4*s))
  have hd (s : ℝ) (hs : s ∈ Set.Icc 0 2) : HasDerivAt f (h s) s := by
    have hpos : 0 < 1+4*s := by linarith [hs.1]
    have hroot := Real.sqrt_pos.mpr hpos
    have hdiff := (Real.hasDerivAt_sqrt hpos.ne').comp s
      (((hasDerivAt_id s).const_mul 4).const_add 1)
    apply (((hasDerivAt_id s).sub_const (1/2)).div hdiff hroot.ne').congr_deriv
    dsimp [h]
    field_simp [hpos.ne', hroot.ne']
    linear_combination (8*s - 4) * (Real.sq_sqrt hpos.le)
  have hcont : ContinuousOn h (Set.uIcc 0 2) := by
    rw [Set.uIcc_of_le (by norm_num)]
    change ContinuousOn (fun s : ℝ ↦ 2 * (1+s)/((1+4*s) * √(1+4*s))) _
    have hn : Continuous (fun s : ℝ ↦ 2 * (1+s)) := by fun_prop
    have hv : Continuous (fun s : ℝ ↦ (1+4*s) * √(1+4*s)) := by fun_prop
    apply hn.continuousOn.div hv.continuousOn
    intro s hs
    have hpos : 0 < 1+4*s := by linarith [hs.1]
    exact mul_ne_zero hpos.ne' (Real.sqrt_pos.mpr hpos).ne'
  calc
    _ = ∫ s in (0:ℝ)..2, h s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      dsimp only
      rw [integral_edgeSection hs.1]
      dsimp [h]
      field_simp
    _ = f 2 - f 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hd s (by simpa [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)] using hs))
      hcont.intervalIntegrable
    _ = 1 := by
      have h9 : √(9 : ℝ) = 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9), Real.sqrt_nonneg 9]
      norm_num [f, h9]

end

end Submission.Obl.Surgery__localizedTetrahedronTori.RoundLink
