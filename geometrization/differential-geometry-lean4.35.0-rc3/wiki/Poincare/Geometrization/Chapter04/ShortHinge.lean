module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Poincare.Geometrization.Chapter04.GeneralExtraction

@[expose] public section

/-!
# GC blueprint, Chapter 4: the short hyperbolic hinge estimate

This file proves AC09, including the elementary hyperbolic-function estimates
used in the printed proof.  The local Alexandrov input is kept as the exact
comparison inequality for the actual hinge, rather than hidden in a global
curvature typeclass.
-/

open Set

namespace Poincare.Geometrization.Chapter04

noncomputable section

/-- The explicit short-hinge scale in AC09. -/
def shortHingeScale (a₀ θ : ℝ) : ℝ :=
  min 1 (min (a₀ / 2) ((Real.sin θ / 2) * Real.tanh a₀))

/-- The explicit AC09 scale is positive under its stated angle and radial
hypotheses. -/
theorem shortHingeScale_pos
    {a₀ θ : ℝ} (ha₀ : 0 < a₀) (hθ₀ : 0 < θ)
    (hθhalf : θ < Real.pi / 2) :
    0 < shortHingeScale a₀ θ := by
  have hθpi : θ < Real.pi := by linarith [Real.pi_pos]
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ hθpi
  have htanh : 0 < Real.tanh a₀ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr ha₀) (Real.cosh_pos a₀)
  rw [shortHingeScale]
  positivity

/-- On `[0,1]`, the quadratic remainder bound for hyperbolic cosine used in
AC09. -/
theorem cosh_sub_one_le_sq {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    Real.cosh u - 1 ≤ u ^ 2 := by
  let t : ℝ := u ^ 2 / 2
  have huu : u * u ≤ 1 := by
    calc
      u * u ≤ u * 1 := mul_le_mul_of_nonneg_left hu₁ hu₀
      _ = u := by ring
      _ ≤ 1 := hu₁
  have ht₀ : 0 ≤ t := by
    dsimp only [t]
    positivity
  have htHalf : t ≤ 1 / 2 := by
    dsimp only [t]
    nlinarith [huu]
  have ht₁ : t < 1 := htHalf.trans_lt (by norm_num)
  have hexp : Real.exp t ≤ 1 / (1 - t) :=
    Real.exp_bound_div_one_sub_of_interval ht₀ ht₁
  have hden : 0 < 1 - t := sub_pos.mpr ht₁
  have hfrac : 1 / (1 - t) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr htHalf)]
  calc
    Real.cosh u - 1 ≤ Real.exp t - 1 :=
      sub_le_sub_right (by simpa only [t] using Real.cosh_le_exp_half_sq u) 1
    _ ≤ 1 / (1 - t) - 1 := sub_le_sub_right hexp 1
    _ ≤ u ^ 2 := by
      dsimp only [t] at hfrac ⊢
      linarith

/-- Hyperbolic tangent is monotone.  This local proof from the subtraction
identity keeps AC09 independent of any extra order API for `tanh`. -/
theorem tanh_mono {u v : ℝ} (huv : u ≤ v) :
    Real.tanh u ≤ Real.tanh v := by
  have hsinh : 0 ≤ Real.sinh (v - u) :=
    Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr huv)
  rw [Real.sinh_sub] at hsinh
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  rw [div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)]
  nlinarith

/-- Hyperbolic cosine is convex on the real line. -/
theorem convexOn_cosh : ConvexOn ℝ Set.univ Real.cosh := by
  apply convexOn_of_deriv2_nonneg' convex_univ
  · exact Real.differentiable_cosh.differentiableOn
  · rw [Real.deriv_cosh]
    exact Real.differentiable_sinh.differentiableOn
  · intro u _hu
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
      Real.deriv_cosh, Real.deriv_sinh]
    exact (Real.cosh_pos u).le

/-- The supporting-line inequality for `cosh`, written in the direction and
normalization used by AC09. -/
theorem cosh_sub_mul_sinh_le_cosh_sub
    {a h : ℝ} (hh : 0 ≤ h) :
    Real.cosh a - h * Real.sinh a ≤ Real.cosh (a - h) := by
  by_cases hh₀ : h = 0
  · subst h
    simp
  have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh₀)
  have hslope := convexOn_cosh.slope_le_of_hasDerivAt
    (x := a - h) (y := a) (Set.mem_univ _) (Set.mem_univ _)
    (by linarith) (Real.hasDerivAt_cosh a)
  rw [slope_def_field, show a - (a - h) = h by ring,
    div_le_iff₀ hhpos] at hslope
  nlinarith

/-- The numerical core of AC09.  `c` is the opposite hyperbolic model
distance and `d` is the actual opposite distance. -/
theorem negative_curvature_short_hinge_estimate
    {θ a₀ a ℓ c d : ℝ}
    (hθ₀ : 0 < θ) (hθhalf : θ < Real.pi / 2)
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hℓ : 0 < ℓ)
    (hshort : ℓ ≤ shortHingeScale a₀ θ)
    (hc : 0 ≤ c) (hdc : d ≤ c)
    (hcosine : Real.cosh c ≤
      Real.cosh a * Real.cosh ℓ -
        Real.sin θ * Real.sinh a * Real.sinh ℓ) :
    (Real.sin θ / 2) * ℓ ≤ a - d := by
  let σ : ℝ := Real.sin θ
  have hθpi : θ < Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  have hσ : 0 < σ := by
    dsimp only [σ]
    exact Real.sin_pos_of_pos_of_lt_pi hθ₀ hθpi
  have hσone : σ ≤ 1 := by
    dsimp only [σ]
    exact Real.sin_le_one θ
  have haPos : 0 < a := ha₀.trans_le ha
  have hℓone : ℓ ≤ 1 :=
    hshort.trans (min_le_left 1 (min (a₀ / 2) ((σ / 2) * Real.tanh a₀)))
  have hℓa₀ : ℓ ≤ a₀ / 2 :=
    hshort.trans ((min_le_right 1 _).trans (min_le_left _ _))
  have hℓtanh₀ : ℓ ≤ (σ / 2) * Real.tanh a₀ :=
    hshort.trans ((min_le_right 1 _).trans (min_le_right _ _))
  have htanh : Real.tanh a₀ ≤ Real.tanh a := tanh_mono ha
  have hσhalf : 0 ≤ σ / 2 := by positivity
  have hℓtanh : ℓ ≤ (σ / 2) * Real.tanh a :=
    hℓtanh₀.trans (mul_le_mul_of_nonneg_left htanh hσhalf)
  have hcoshℓ : Real.cosh ℓ ≤ 1 + ℓ ^ 2 := by
    linarith [cosh_sub_one_le_sq hℓ.le hℓone]
  have hsinhℓ : ℓ ≤ Real.sinh ℓ :=
    Real.self_le_sinh_iff.mpr hℓ.le
  have hsinHa : 0 ≤ σ * Real.sinh a :=
    mul_nonneg hσ.le (Real.sinh_nonneg_iff.mpr haPos.le)
  have hcoshStep :
      Real.cosh a * Real.cosh ℓ ≤ Real.cosh a * (1 + ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left hcoshℓ (Real.cosh_pos a).le
  have hsinhStep :
      σ * Real.sinh a * ℓ ≤ σ * Real.sinh a * Real.sinh ℓ :=
    mul_le_mul_of_nonneg_left hsinhℓ hsinHa
  have htanhIdentity : Real.cosh a * Real.tanh a = Real.sinh a := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [ne_of_gt (Real.cosh_pos a)]
  have hsquare : ℓ * ℓ ≤ ℓ * ((σ / 2) * Real.tanh a) :=
    mul_le_mul_of_nonneg_left hℓtanh hℓ.le
  have hmiddle :
      Real.cosh a * ℓ ^ 2 ≤ (σ / 2) * Real.sinh a * ℓ := by
    calc
      Real.cosh a * ℓ ^ 2 = Real.cosh a * (ℓ * ℓ) := by ring
      _ ≤ Real.cosh a * (ℓ * ((σ / 2) * Real.tanh a)) :=
        mul_le_mul_of_nonneg_left hsquare (Real.cosh_pos a).le
      _ = (σ / 2) * Real.sinh a * ℓ := by
        rw [← htanhIdentity]
        ring
  have hmodel :
      Real.cosh c ≤ Real.cosh a - (σ / 2) * Real.sinh a * ℓ := by
    calc
      Real.cosh c ≤ Real.cosh a * Real.cosh ℓ -
          σ * Real.sinh a * Real.sinh ℓ := by simpa only [σ] using hcosine
      _ ≤ Real.cosh a * (1 + ℓ ^ 2) - σ * Real.sinh a * ℓ := by
        linarith
      _ ≤ Real.cosh a - (σ / 2) * Real.sinh a * ℓ := by
        nlinarith
  let h : ℝ := (σ / 2) * ℓ
  have hh : 0 ≤ h := by
    dsimp only [h]
    positivity
  have hσℓ : σ * ℓ ≤ ℓ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hσone hℓ.le
  have hab : 0 < a - h := by
    dsimp only [h]
    nlinarith
  have hmodel' : Real.cosh c ≤ Real.cosh (a - h) := by
    calc
      Real.cosh c ≤ Real.cosh a - h * Real.sinh a := by
        dsimp only [h]
        nlinarith [hmodel]
      _ ≤ Real.cosh (a - h) := cosh_sub_mul_sinh_le_cosh_sub hh
  have hcah : c ≤ a - h := by
    have habs := Real.cosh_le_cosh.mp hmodel'
    rw [abs_of_nonneg hc, abs_of_nonneg hab.le] at habs
    exact habs
  dsimp only [h, σ] at hcah ⊢
  linarith

/-- The exact local comparison datum required for the actual hinge in AC09.
The final field combines the angle bound with the hyperbolic cosine law; the
other two fields are the lower-curvature comparison to the model distance. -/
structure ShortHingeComparisonAtMinusOne
    {X : Type*} [PseudoMetricSpace X] (x y z : X) (θ : ℝ) where
  modelDistance : ℝ
  modelDistance_nonneg : 0 ≤ modelDistance
  opposite_le_model : dist y z ≤ modelDistance
  cosineLawUpper : Real.cosh modelDistance ≤
    Real.cosh (dist x z) * Real.cosh (dist x y) -
      Real.sin θ * Real.sinh (dist x z) * Real.sinh (dist x y)

/-- **AC09, an explicit negative-curvature estimate.** -/
theorem short_hinge_distance_drop
    {X : Type*} [PseudoMetricSpace X] {x y z : X}
    {θ a₀ : ℝ} (hθ₀ : 0 < θ) (hθhalf : θ < Real.pi / 2)
    (ha₀ : 0 < a₀) (ha : a₀ ≤ dist x z) (hxy : 0 < dist x y)
    (hshort : dist x y ≤ shortHingeScale a₀ θ)
    (H : ShortHingeComparisonAtMinusOne x y z θ) :
    (Real.sin θ / 2) * dist x y ≤ dist x z - dist y z :=
  negative_curvature_short_hinge_estimate
    hθ₀ hθhalf ha₀ ha hxy hshort H.modelDistance_nonneg
    H.opposite_le_model H.cosineLawUpper

end

end Poincare.Geometrization.Chapter04
