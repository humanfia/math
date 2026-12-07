import Submission.Trefoil
import Submission.TrefoilPushout
import Submission.VanKampen
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle

open scoped unitInterval ContinuousMap
open CategoryTheory
open Topology
open LeanEval.KnotTheory

namespace Submission.TrefoilGeometry

open Submission.Helpers
open Submission.CompactInvariant

noncomputable section

abbrev C2 := EuclideanSpace ℂ (Fin 2)

def c2 (z w : ℂ) : C2 :=
  EuclideanSpace.single 0 z + EuclideanSpace.single 1 w

@[simp]
theorem c2_apply_zero (z w : ℂ) : (c2 z w).ofLp 0 = z := by
  simp [c2]

@[simp]
theorem c2_apply_one (z w : ℂ) : (c2 z w).ofLp 1 = w := by
  simp [c2]

def r3ToC2Linear : R3 →ₗ[ℝ] C2 where
  toFun v := c2 ⟨v.ofLp 0, v.ofLp 1⟩ ⟨0, v.ofLp 2⟩
  map_add' v w := by
    ext i
    fin_cases i <;> apply Complex.ext <;> simp [c2]
  map_smul' scalar v := by
    ext i
    fin_cases i <;> apply Complex.ext <;> simp [c2]

theorem r3ToC2Linear_norm (v : R3) : ‖r3ToC2Linear v‖ = ‖v‖ := by
  have hsquare : ‖r3ToC2Linear v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [r3ToC2Linear, Complex.sq_norm, Complex.normSq_apply]
    rw [show (∑ x : Fin 3, v.ofLp x ^ 2) =
        v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 by
      simp [Fin.sum_univ_succ]
      ring]
    ring
  nlinarith [norm_nonneg (r3ToC2Linear v), norm_nonneg v]

def r3ToC2Isometry : R3 →ₗᵢ[ℝ] C2 :=
  ⟨r3ToC2Linear, r3ToC2Linear_norm⟩

def complexNorth : C2 := c2 0 1

theorem complexNorth_norm : ‖complexNorth‖ = 1 := by
  have hsquare : ‖complexNorth‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [complexNorth, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [norm_nonneg complexNorth]

theorem r3ToC2Isometry_mem_orthogonal (v : R3) :
    r3ToC2Isometry v ∈ (ℝ ∙ complexNorth)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [show inner ℝ complexNorth (r3ToC2Isometry v) =
      Complex.re (inner ℂ complexNorth (r3ToC2Isometry v)) from
    real_inner_eq_re_inner ℂ _ _]
  rw [PiLp.inner_apply]
  simp [r3ToC2Isometry, r3ToC2Linear, complexNorth, c2, RCLike.inner_apply]

def r3ToComplexEquator : R3 →ₗᵢ[ℝ] (ℝ ∙ complexNorth)ᗮ :=
  LinearIsometry.mk
    (LinearMap.codRestrict ((ℝ ∙ complexNorth)ᗮ) r3ToC2Linear
      r3ToC2Isometry_mem_orthogonal)
    (fun v => by rw [Submodule.coe_norm]; exact r3ToC2Linear_norm v)

theorem r3ToComplexEquator_surjective : Function.Surjective r3ToComplexEquator := by
  intro y
  have hinner : inner ℝ complexNorth (y : C2) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  have hreal : ((y : C2).ofLp 1).re = 0 := by
    rw [show inner ℝ complexNorth (y : C2) =
        Complex.re (inner ℂ complexNorth (y : C2)) from
      real_inner_eq_re_inner ℂ _ _] at hinner
    rw [PiLp.inner_apply] at hinner
    simpa [complexNorth, c2, RCLike.inner_apply] using hinner
  let v := r3 ((y : C2).ofLp 0).re ((y : C2).ofLp 0).im ((y : C2).ofLp 1).im
  refine ⟨v, Subtype.ext ?_⟩
  ext i
  fin_cases i
  · apply Complex.ext <;> simp [r3ToComplexEquator, r3ToC2Linear, v]
  · apply Complex.ext <;> simp [r3ToComplexEquator, r3ToC2Linear, v, hreal]

def r3ComplexEquatorEquiv : R3 ≃ₗᵢ[ℝ] (ℝ ∙ complexNorth)ᗮ :=
  LinearIsometryEquiv.ofSurjective r3ToComplexEquator r3ToComplexEquator_surjective

@[simp]
theorem r3ComplexEquatorEquiv_coe (v : R3) :
    (r3ComplexEquatorEquiv v : C2) = r3ToC2Linear v := by
  rfl

def torusScale : ℝ := 2 / Real.sqrt 3

theorem torusScale_ne_zero : torusScale ≠ 0 := by
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  exact div_ne_zero (by norm_num) hsqrt

noncomputable def torusSphereHomeomorph :
    OnePoint R3 ≃ₜ Metric.sphere (0 : C2) 1 :=
  ((Homeomorph.smulOfNeZero torusScale torusScale_ne_zero).onePointCongr).trans
    ((r3ComplexEquatorEquiv.toHomeomorph.onePointCongr).trans
      (onePointHyperplaneHomeoUnitSphere complexNorth_norm))

private theorem circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  calc
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = Complex.normSq (z : ℂ) := by
      rw [Complex.normSq_apply]
      ring
    _ = ‖(z : ℂ)‖ ^ 2 := (Complex.sq_norm (z : ℂ)).symm
    _ = 1 := by rw [Circle.norm_coe]; norm_num

private theorem circle_re_le_one (z : Circle) : (z : ℂ).re ≤ 1 := by
  have hre := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at hre
  linarith [le_abs_self (z : ℂ).re]

private theorem circle_re_ge_neg_one (z : Circle) : -1 ≤ (z : ℂ).re := by
  have hre := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at hre
  linarith [neg_abs_le (z : ℂ).re]

def meridianForwardComplex (z : Circle) : ℂ :=
  Complex.ofReal ((1 + 2 * (z : ℂ).re) / (2 + (z : ℂ).re)) +
    Complex.ofReal (Real.sqrt 3 * (z : ℂ).im / (2 + (z : ℂ).re)) * Complex.I

theorem meridianForwardComplex_norm (z : Circle) : ‖meridianForwardComplex z‖ = 1 := by
  have hden : 2 + (z : ℂ).re ≠ 0 := by
    linarith [circle_re_ge_neg_one z]
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := by norm_num
  have hsq := circle_re_sq_add_im_sq z
  have hnormsq : ‖meridianForwardComplex z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [meridianForwardComplex, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero]
    field_simp
    nlinarith
  nlinarith [norm_nonneg (meridianForwardComplex z)]

def meridianInverseComplex (z : Circle) : ℂ :=
  Complex.ofReal ((2 * (z : ℂ).re - 1) / (2 - (z : ℂ).re)) +
    Complex.ofReal (Real.sqrt 3 * (z : ℂ).im / (2 - (z : ℂ).re)) * Complex.I

theorem meridianInverseComplex_norm (z : Circle) : ‖meridianInverseComplex z‖ = 1 := by
  have hden : 2 - (z : ℂ).re ≠ 0 := by
    linarith [circle_re_le_one z]
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := by norm_num
  have hsq := circle_re_sq_add_im_sq z
  have hnormsq : ‖meridianInverseComplex z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [meridianInverseComplex, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero]
    field_simp
    nlinarith
  nlinarith [norm_nonneg (meridianInverseComplex z)]

def meridianForward (z : Circle) : Circle :=
  ⟨meridianForwardComplex z, mem_sphere_zero_iff_norm.mpr (meridianForwardComplex_norm z)⟩

def meridianInverse (z : Circle) : Circle :=
  ⟨meridianInverseComplex z, mem_sphere_zero_iff_norm.mpr (meridianInverseComplex_norm z)⟩

theorem meridianInverse_forward (z : Circle) : meridianInverse (meridianForward z) = z := by
  apply Subtype.ext
  apply Complex.ext
  · simp only [meridianInverse, meridianForward, meridianInverseComplex,
      meridianForwardComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    change (2 * ((1 + 2 * (z : ℂ).re) / (2 + (z : ℂ).re)) - 1) /
        (2 - ((1 + 2 * (z : ℂ).re) / (2 + (z : ℂ).re))) = (z : ℂ).re
    have hden : 2 + (z : ℂ).re ≠ 0 := by linarith [circle_re_ge_neg_one z]
    field_simp
    ring
  · simp only [meridianInverse, meridianForward, meridianInverseComplex,
      meridianForwardComplex, Complex.add_im, Complex.add_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero]
    change Real.sqrt 3 * (Real.sqrt 3 * (z : ℂ).im / (2 + (z : ℂ).re)) /
        (2 - ((1 + 2 * (z : ℂ).re) / (2 + (z : ℂ).re))) = (z : ℂ).im
    have hden : 2 + (z : ℂ).re ≠ 0 := by linarith [circle_re_ge_neg_one z]
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := by norm_num
    field_simp [hden]
    norm_num [hsqrt]
    ring

theorem meridianForward_inverse (z : Circle) : meridianForward (meridianInverse z) = z := by
  apply Subtype.ext
  apply Complex.ext
  · simp only [meridianInverse, meridianForward, meridianInverseComplex,
      meridianForwardComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    change (1 + 2 * ((2 * (z : ℂ).re - 1) / (2 - (z : ℂ).re))) /
        (2 + ((2 * (z : ℂ).re - 1) / (2 - (z : ℂ).re))) = (z : ℂ).re
    have hden : 2 - (z : ℂ).re ≠ 0 := by linarith [circle_re_le_one z]
    field_simp
    ring
  · simp only [meridianInverse, meridianForward, meridianInverseComplex,
      meridianForwardComplex, Complex.add_im, Complex.add_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero]
    change Real.sqrt 3 * (Real.sqrt 3 * (z : ℂ).im / (2 - (z : ℂ).re)) /
        (2 + ((2 * (z : ℂ).re - 1) / (2 - (z : ℂ).re))) = (z : ℂ).im
    have hden : 2 - (z : ℂ).re ≠ 0 := by linarith [circle_re_le_one z]
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := by norm_num
    field_simp [hden]
    norm_num [hsqrt]
    ring

private theorem continuous_meridianForward : Continuous meridianForward := by
  apply Continuous.subtype_mk
  let hre : Continuous (fun z : Circle => (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  let him : Continuous (fun z : Circle => (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have hfirst : Continuous (fun z : Circle =>
      (1 + 2 * (z : ℂ).re) / (2 + (z : ℂ).re)) :=
    (continuous_const.add (hre.const_mul 2)).div (continuous_const.add hre)
      (fun z => by linarith [circle_re_ge_neg_one z])
  have hsecond : Continuous (fun z : Circle =>
      Real.sqrt 3 * (z : ℂ).im / (2 + (z : ℂ).re)) :=
    (continuous_const.mul him).div (continuous_const.add hre)
      (fun z => by linarith [circle_re_ge_neg_one z])
  change Continuous (fun z : Circle =>
    Complex.ofReal ((1 + 2 * (z : ℂ).re) / (2 + (z : ℂ).re)) +
      Complex.ofReal (Real.sqrt 3 * (z : ℂ).im / (2 + (z : ℂ).re)) * Complex.I)
  have hcomplex := (Complex.continuous_ofReal.comp hfirst).add
    ((Complex.continuous_ofReal.comp hsecond).mul
      (continuous_const : Continuous (fun _ : Circle => Complex.I)))
  change Continuous (fun z : Circle =>
    Complex.ofReal ((1 + 2 * (z : ℂ).re) / (2 + (z : ℂ).re)) +
      Complex.ofReal (Real.sqrt 3 * (z : ℂ).im / (2 + (z : ℂ).re)) * Complex.I) at hcomplex
  exact hcomplex

private theorem continuous_meridianInverse : Continuous meridianInverse := by
  apply Continuous.subtype_mk
  let hre : Continuous (fun z : Circle => (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  let him : Continuous (fun z : Circle => (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have hfirst : Continuous (fun z : Circle =>
      (2 * (z : ℂ).re - 1) / (2 - (z : ℂ).re)) :=
    (hre.const_mul 2 |>.sub continuous_const).div (continuous_const.sub hre)
      (fun z => by linarith [circle_re_le_one z])
  have hsecond : Continuous (fun z : Circle =>
      Real.sqrt 3 * (z : ℂ).im / (2 - (z : ℂ).re)) :=
    (continuous_const.mul him).div (continuous_const.sub hre)
      (fun z => by linarith [circle_re_le_one z])
  change Continuous (fun z : Circle =>
    Complex.ofReal ((2 * (z : ℂ).re - 1) / (2 - (z : ℂ).re)) +
      Complex.ofReal (Real.sqrt 3 * (z : ℂ).im / (2 - (z : ℂ).re)) * Complex.I)
  have hcomplex := (Complex.continuous_ofReal.comp hfirst).add
    ((Complex.continuous_ofReal.comp hsecond).mul
      (continuous_const : Continuous (fun _ : Circle => Complex.I)))
  change Continuous (fun z : Circle =>
    Complex.ofReal ((2 * (z : ℂ).re - 1) / (2 - (z : ℂ).re)) +
      Complex.ofReal (Real.sqrt 3 * (z : ℂ).im / (2 - (z : ℂ).re)) * Complex.I) at hcomplex
  exact hcomplex

def meridianHomeomorph : Circle ≃ₜ Circle where
  toFun := meridianForward
  invFun := meridianInverse
  left_inv := meridianInverse_forward
  right_inv := meridianForward_inverse
  continuous_toFun := continuous_meridianForward
  continuous_invFun := continuous_meridianInverse

def meridianPhase (t : ℝ) : Circle := meridianHomeomorph (Circle.exp t)

@[simp]
theorem meridianHomeomorph_symm_phase (t : ℝ) :
    meridianHomeomorph.symm (meridianPhase t) = Circle.exp t := by
  exact meridianHomeomorph.left_inv (Circle.exp t)

theorem meridianPhase_coe (t : ℝ) :
    (meridianPhase t : ℂ) =
      ⟨(1 + 2 * Real.cos t) / (2 + Real.cos t),
        Real.sqrt 3 * Real.sin t / (2 + Real.cos t)⟩ := by
  change meridianForwardComplex (Circle.exp t) = _
  apply Complex.ext
  · simp only [meridianForwardComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · simp only [meridianForwardComplex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem torusCurve_norm_sq (t : ℝ) :
    ‖torusCurve t‖ ^ 2 = 5 + 4 * Real.cos (3 * t) := by
  rw [torusCurve, r3_norm_sq]
  simp only [torusRadius]
  calc
    ((2 + Real.cos (3 * t)) * Real.cos (2 * t)) ^ 2 +
          ((2 + Real.cos (3 * t)) * Real.sin (2 * t)) ^ 2 + Real.sin (3 * t) ^ 2 =
        (2 + Real.cos (3 * t)) ^ 2 *
          (Real.cos (2 * t) ^ 2 + Real.sin (2 * t) ^ 2) + Real.sin (3 * t) ^ 2 := by ring
    _ = (2 + Real.cos (3 * t)) ^ 2 + Real.sin (3 * t) ^ 2 := by
      rw [Real.cos_sq_add_sin_sq]
      ring
    _ = 5 + 4 * Real.cos (3 * t) := by
      nlinarith [Real.sin_sq_add_cos_sq (3 * t)]

theorem torusSphere_torusCurve (t : ℝ) :
    (torusSphereHomeomorph (torusCurve t : OnePoint R3) : C2) =
      c2 ((Real.sqrt 3 / 2 : ℝ) • (Circle.exp (2 * t) : ℂ))
        ((1 / 2 : ℝ) • (meridianPhase (3 * t) : ℂ)) := by
  change (stereoInvFun complexNorth_norm
      (r3ComplexEquatorEquiv (torusScale • torusCurve t)) : C2) = _
  rw [show (stereoInvFun complexNorth_norm
      (r3ComplexEquatorEquiv (torusScale • torusCurve t)) : C2) =
        stereoInvFunAux complexNorth
          (r3ComplexEquatorEquiv (torusScale • torusCurve t)) from rfl]
  rw [stereoInvFunAux_apply]
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt_pos
  have hsqrt_sq : (Real.sqrt 3) ^ 2 = 3 := by norm_num
  have hscale_pos : 0 < torusScale := div_pos (by norm_num) hsqrt_pos
  have hscale_sq : torusScale ^ 2 = (4 / 3 : ℝ) := by
    dsimp [torusScale]
    rw [div_pow, hsqrt_sq]
    norm_num
  have hnorm : ‖r3ComplexEquatorEquiv (torusScale • torusCurve t)‖ ^ 2 =
      (4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) := by
    rw [r3ComplexEquatorEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos hscale_pos, mul_pow, hscale_sq, torusCurve_norm_sq]
  have hden : 2 + Real.cos (3 * t) ≠ 0 := by
    have hc := (abs_le.mp (Real.abs_cos_le_one (3 * t))).1
    linarith
  have hbig : 5 + 4 * Real.cos (3 * t) + 3 ≠ 0 := by
    intro h
    apply hden
    linarith
  have hnormCoe : ‖(r3ComplexEquatorEquiv (torusScale • torusCurve t) : C2)‖ ^ 2 =
      (4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) := by
    rw [← Submodule.coe_norm]
    exact hnorm
  have hw0 : (r3ComplexEquatorEquiv (torusScale • torusCurve t) : C2).ofLp 0 =
      torusScale • (⟨torusRadius t * Real.cos (2 * t),
        torusRadius t * Real.sin (2 * t)⟩ : ℂ) := by
    rw [r3ComplexEquatorEquiv_coe]
    simp [r3ToC2Linear, torusCurve]
  have hw1 : (r3ComplexEquatorEquiv (torusScale • torusCurve t) : C2).ofLp 1 =
      torusScale • (⟨0, Real.sin (3 * t)⟩ : ℂ) := by
    rw [r3ComplexEquatorEquiv_coe]
    simp [r3ToC2Linear, torusCurve]
  rw [hnormCoe]
  apply PiLp.ext
  intro i
  fin_cases i
  · change (((4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) + 4)⁻¹ •
        (4 • (r3ComplexEquatorEquiv (torusScale • torusCurve t) : C2) +
          ((4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) - 4) • complexNorth)).ofLp 0 =
        (c2 ((Real.sqrt 3 / 2 : ℝ) • (Circle.exp (2 * t) : ℂ))
          ((1 / 2 : ℝ) • (meridianPhase (3 * t) : ℂ))).ofLp 0
    rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      c2_apply_zero]
    change ((4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) + 4)⁻¹ •
        (4 • (r3ComplexEquatorEquiv (torusScale • torusCurve t) : C2).ofLp 0 +
          ((4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) - 4) • complexNorth.ofLp 0) =
        (Real.sqrt 3 / 2 : ℝ) • (Circle.exp (2 * t) : ℂ)
    rw [hw0]
    have hnorth0 : complexNorth.ofLp 0 = 0 := by simp [complexNorth]
    rw [hnorth0, smul_zero, add_zero]
    apply Complex.ext
    · simp only [Complex.smul_re, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re]
      dsimp [torusScale, torusRadius]
      field_simp [hbig, hsqrt_ne]
      rw [hsqrt_sq]
      ring
    · simp only [Complex.smul_im, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im]
      dsimp [torusScale, torusRadius]
      field_simp [hbig, hsqrt_ne]
      rw [hsqrt_sq]
      ring
  · rw [meridianPhase_coe]
    change (((4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) + 4)⁻¹ •
        (4 • (r3ComplexEquatorEquiv (torusScale • torusCurve t) : C2) +
          ((4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) - 4) • complexNorth)).ofLp 1 =
        (c2 ((Real.sqrt 3 / 2 : ℝ) • (Circle.exp (2 * t) : ℂ))
          ((1 / 2 : ℝ) •
            (⟨(1 + 2 * Real.cos (3 * t)) / (2 + Real.cos (3 * t)),
              Real.sqrt 3 * Real.sin (3 * t) / (2 + Real.cos (3 * t))⟩ : ℂ))).ofLp 1
    rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      c2_apply_one]
    change ((4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) + 4)⁻¹ •
        (4 • (r3ComplexEquatorEquiv (torusScale • torusCurve t) : C2).ofLp 1 +
          ((4 / 3 : ℝ) * (5 + 4 * Real.cos (3 * t)) - 4) • complexNorth.ofLp 1) =
        (1 / 2 : ℝ) •
          (⟨(1 + 2 * Real.cos (3 * t)) / (2 + Real.cos (3 * t)),
            Real.sqrt 3 * Real.sin (3 * t) / (2 + Real.cos (3 * t))⟩ : ℂ)
    rw [hw1]
    have hnorth1 : complexNorth.ofLp 1 = 1 := by simp [complexNorth]
    rw [hnorth1]
    apply Complex.ext
    · simp only [Complex.smul_re, Complex.add_re, Complex.one_re]
      dsimp [torusScale]
      field_simp [hbig, hden, hsqrt_ne]
      ring
    · simp only [Complex.smul_im, Complex.add_im, Complex.one_im]
      dsimp [torusScale]
      field_simp [hbig, hden, hsqrt_ne]
      rw [hsqrt_sq]
      ring

abbrev Sphere3 := Metric.sphere (0 : C2) 1

def sphereFirst (p : Sphere3) : ℂ := (p : C2).ofLp 0

def sphereSecond (p : Sphere3) : ℂ := (p : C2).ofLp 1

theorem sphere_norm_sq (p : Sphere3) :
    ‖sphereFirst p‖ ^ 2 + ‖sphereSecond p‖ ^ 2 = 1 := by
  have hp : ‖(p : C2)‖ = 1 := by
    have hp := p.property
    rw [Metric.mem_sphere, dist_zero_right] at hp
    exact hp
  have hp2 := congrArg (fun x : ℝ => x ^ 2) hp
  rw [EuclideanSpace.norm_sq_eq] at hp2
  simpa [sphereFirst, sphereSecond, Fin.sum_univ_succ] using hp2

def complexPhase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, by
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

@[simp]
theorem complexPhase_coe (z : ℂ) (hz : z ≠ 0) :
    (complexPhase z hz : ℂ) = ‖z‖⁻¹ • z := rfl

theorem norm_smul_complexPhase (z : ℂ) (hz : z ≠ 0) :
    ‖z‖ • (complexPhase z hz : ℂ) = z := by
  rw [complexPhase_coe, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

def sphereTorusCurve (t : ℝ) : Sphere3 :=
  torusSphereHomeomorph (torusCurve t : OnePoint R3)

theorem sphereTorusCurve_coe (t : ℝ) :
    (sphereTorusCurve t : C2) =
      c2 ((Real.sqrt 3 / 2 : ℝ) • (Circle.exp (2 * t) : ℂ))
        ((1 / 2 : ℝ) • (meridianPhase (3 * t) : ℂ)) :=
  torusSphere_torusCurve t

theorem sphereTorusCurve_first (t : ℝ) :
    sphereFirst (sphereTorusCurve t) =
      (Real.sqrt 3 / 2 : ℝ) • (Circle.exp (2 * t) : ℂ) := by
  rw [sphereFirst, sphereTorusCurve_coe, c2_apply_zero]

theorem sphereTorusCurve_second (t : ℝ) :
    sphereSecond (sphereTorusCurve t) =
      (1 / 2 : ℝ) • (meridianPhase (3 * t) : ℂ) := by
  rw [sphereSecond, sphereTorusCurve_coe, c2_apply_one]

theorem sqrt_three_div_two_pos : 0 < Real.sqrt 3 / 2 := by positivity

theorem sphereTorusCurve_first_norm (t : ℝ) :
    ‖sphereFirst (sphereTorusCurve t)‖ = Real.sqrt 3 / 2 := by
  rw [sphereTorusCurve_first, norm_smul, Real.norm_eq_abs, abs_of_pos sqrt_three_div_two_pos,
    Circle.norm_coe, mul_one]

theorem sphereTorusCurve_second_norm (t : ℝ) :
    ‖sphereSecond (sphereTorusCurve t)‖ = 1 / 2 := by
  rw [sphereTorusCurve_second, norm_smul, Real.norm_eq_abs]
  norm_num [Circle.norm_coe]

theorem sphereTorusCurve_first_ne_zero (t : ℝ) : sphereFirst (sphereTorusCurve t) ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (sphereTorusCurve_first_norm t ▸ sqrt_three_div_two_pos))

theorem sphereTorusCurve_second_ne_zero (t : ℝ) : sphereSecond (sphereTorusCurve t) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [sphereTorusCurve_second_norm]; norm_num)

theorem complexPhase_sphereTorusCurve_first (t : ℝ) :
    complexPhase (sphereFirst (sphereTorusCurve t)) (sphereTorusCurve_first_ne_zero t) =
      Circle.exp (2 * t) := by
  apply Subtype.ext
  rw [complexPhase_coe, sphereTorusCurve_first, norm_smul, Real.norm_eq_abs,
    abs_of_pos sqrt_three_div_two_pos, Circle.norm_coe, mul_one]
  simp only [smul_smul]
  field_simp
  simp

theorem complexPhase_sphereTorusCurve_second (t : ℝ) :
    complexPhase (sphereSecond (sphereTorusCurve t)) (sphereTorusCurve_second_ne_zero t) =
      meridianPhase (3 * t) := by
  apply Subtype.ext
  rw [complexPhase_coe, sphereTorusCurve_second, norm_smul, Real.norm_eq_abs,
    Circle.norm_coe, mul_one]
  rw [smul_smul]
  norm_num

def unmeridianPhase (w : ℂ) (hw : w ≠ 0) : Circle :=
  meridianHomeomorph.symm (complexPhase w hw)

theorem unmeridianPhase_sphereTorusCurve_second (t : ℝ) :
    unmeridianPhase (sphereSecond (sphereTorusCurve t))
        (sphereTorusCurve_second_ne_zero t) = Circle.exp (3 * t) := by
  rw [unmeridianPhase, complexPhase_sphereTorusCurve_second,
    meridianHomeomorph_symm_phase]

def sphereSlope (p : Sphere3) (hz : sphereFirst p ≠ 0) (hw : sphereSecond p ≠ 0) :
    Circle := (complexPhase (sphereFirst p) hz) ^ 3 /
      (unmeridianPhase (sphereSecond p) hw) ^ 2

theorem sphereTorusCurve_slope (t : ℝ) :
    sphereSlope (sphereTorusCurve t) (sphereTorusCurve_first_ne_zero t)
      (sphereTorusCurve_second_ne_zero t) = 1 := by
  rw [sphereSlope, complexPhase_sphereTorusCurve_first,
    unmeridianPhase_sphereTorusCurve_second]
  simp [← Circle.exp_natCast_mul]
  ring_nf
  simp

theorem circle_bézout_parameter {u q : Circle} (h : u ^ 3 = q ^ 2) :
    ∃ t : ℝ, u = Circle.exp (2 * t) ∧ q = Circle.exp (3 * t) := by
  let tau : Circle := q / u
  have hu : tau ^ 2 = u := by
    dsimp [tau]
    rw [div_pow, ← h]
    simp [pow_succ]
  have hq : tau ^ 3 = q := by
    dsimp [tau]
    rw [div_pow, h]
    simp [pow_succ]
  rcases Circle.exp_surjective tau with ⟨t, ht⟩
  refine ⟨t, ?_, ?_⟩
  · rw [← hu, ← ht]
    exact (Circle.exp_natCast_mul t 2).symm
  · rw [← hq, ← ht]
    exact (Circle.exp_natCast_mul t 3).symm

theorem sphereTorusCurve_mem_of_coordinates (p : Sphere3)
    (hz : sphereFirst p ≠ 0) (hw : sphereSecond p ≠ 0)
    (hfirst : ‖sphereFirst p‖ = Real.sqrt 3 / 2)
    (hsecond : ‖sphereSecond p‖ = 1 / 2)
    (hslope : sphereSlope p hz hw = 1) :
    p ∈ Set.range sphereTorusCurve := by
  have hrelation : (complexPhase (sphereFirst p) hz) ^ 3 =
      (unmeridianPhase (sphereSecond p) hw) ^ 2 := by
    exact eq_of_div_eq_one hslope
  rcases circle_bézout_parameter hrelation with ⟨t, hu, hq⟩
  refine ⟨t, Subtype.ext ?_⟩
  symm
  apply PiLp.ext
  intro i
  fin_cases i
  · change (p : C2).ofLp 0 = (sphereTorusCurve t : C2).ofLp 0
    rw [sphereTorusCurve_coe, c2_apply_zero]
    calc
      (p : C2).ofLp 0 = sphereFirst p := rfl
      _ = ‖sphereFirst p‖ • (complexPhase (sphereFirst p) hz : ℂ) :=
        (norm_smul_complexPhase (sphereFirst p) hz).symm
      _ = (Real.sqrt 3 / 2 : ℝ) • (Circle.exp (2 * t) : ℂ) := by rw [hfirst, hu]
  · change (p : C2).ofLp 1 = (sphereTorusCurve t : C2).ofLp 1
    rw [sphereTorusCurve_coe, c2_apply_one]
    have hphase : complexPhase (sphereSecond p) hw = meridianPhase (3 * t) := by
      change complexPhase (sphereSecond p) hw = meridianHomeomorph (Circle.exp (3 * t))
      rw [← hq]
      exact (meridianHomeomorph.apply_symm_apply (complexPhase (sphereSecond p) hw)).symm
    calc
      (p : C2).ofLp 1 = sphereSecond p := rfl
      _ = ‖sphereSecond p‖ • (complexPhase (sphereSecond p) hw : ℂ) :=
        (norm_smul_complexPhase (sphereSecond p) hw).symm
      _ = (1 / 2 : ℝ) • (meridianPhase (3 * t) : ℂ) := by rw [hsecond, hphase]

theorem ambientSphere_image_torusCurve :
    torusSphereHomeomorph ''
        Set.range (fun t => (torusKnot.curve t : OnePoint R3)) =
      Set.range sphereTorusCurve := by
  ext p
  constructor
  · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(torusCurve t : OnePoint R3), ⟨t, rfl⟩, rfl⟩

abbrev SphereTorusComplement := {p : Sphere3 // p ∉ Set.range sphereTorusCurve}

noncomputable def ambientTorusSphereComplementHomeomorph :
    AmbientKnotComplement torusKnot ≃ₜ SphereTorusComplement :=
  torusSphereHomeomorph.subtype fun p => by
    rw [← ambientSphere_image_torusCurve]
    constructor
    · intro hp himage
      rcases himage with ⟨q, hq, heq⟩
      exact hp ((torusSphereHomeomorph.injective heq) ▸ hq)
    · intro hp hprange
      exact hp ⟨p, hprange, rfl⟩

abbrev NonzeroSphere :=
  {p : Sphere3 // sphereFirst p ≠ 0 ∧ sphereSecond p ≠ 0}

def nonzeroFirstPhase (p : NonzeroSphere) : Circle :=
  complexPhase (sphereFirst p) p.property.1

def nonzeroSecondPhase (p : NonzeroSphere) : Circle :=
  unmeridianPhase (sphereSecond p) p.property.2

def nonzeroSlope (p : NonzeroSphere) : Circle :=
  nonzeroFirstPhase p ^ 3 / nonzeroSecondPhase p ^ 2

private theorem continuous_sphereFirst : Continuous sphereFirst :=
  (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val

private theorem continuous_sphereSecond : Continuous sphereSecond :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val

theorem isOpen_nonzeroSphere_carrier :
    IsOpen {p : Sphere3 | sphereFirst p ≠ 0 ∧ sphereSecond p ≠ 0} := by
  exact ((isClosed_singleton.preimage continuous_sphereFirst).isOpen_compl).inter
    ((isClosed_singleton.preimage continuous_sphereSecond).isOpen_compl)

private theorem continuous_nonzeroFirstPhase : Continuous nonzeroFirstPhase := by
  apply Continuous.subtype_mk
  change Continuous (fun p : NonzeroSphere =>
    ‖sphereFirst p‖⁻¹ • sphereFirst p)
  exact ((continuous_norm.comp (continuous_sphereFirst.comp continuous_subtype_val)).inv₀
    (fun p => norm_ne_zero_iff.mpr p.property.1)).smul
      (continuous_sphereFirst.comp continuous_subtype_val)

private theorem continuous_nonzeroRawSecondPhase :
    Continuous (fun p : NonzeroSphere =>
      complexPhase (sphereSecond p) p.property.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : NonzeroSphere =>
    ‖sphereSecond p‖⁻¹ • sphereSecond p)
  exact ((continuous_norm.comp (continuous_sphereSecond.comp continuous_subtype_val)).inv₀
    (fun p => norm_ne_zero_iff.mpr p.property.2)).smul
      (continuous_sphereSecond.comp continuous_subtype_val)

private theorem continuous_nonzeroSecondPhase : Continuous nonzeroSecondPhase :=
  meridianHomeomorph.symm.continuous.comp continuous_nonzeroRawSecondPhase

theorem continuous_nonzeroSlope : Continuous nonzeroSlope := by
  exact (continuous_nonzeroFirstPhase.pow 3).mul (continuous_nonzeroSecondPhase.pow 2).inv

def SphereGood : Set Sphere3 :=
  Subtype.val '' {p : NonzeroSphere | nonzeroSlope p ≠ 1}

theorem sphereGood_iff (p : Sphere3) :
    p ∈ SphereGood ↔ ∃ (hz : sphereFirst p ≠ 0) (hw : sphereSecond p ≠ 0),
      sphereSlope p hz hw ≠ 1 := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.property.1, q.property.2, hq⟩
  · rintro ⟨hz, hw, hslope⟩
    exact ⟨⟨p, hz, hw⟩, hslope, rfl⟩

theorem isOpen_sphereGood : IsOpen SphereGood := by
  let inclusion : NonzeroSphere → Sphere3 := Subtype.val
  have hopenEmbedding : IsOpenEmbedding inclusion :=
    isOpen_nonzeroSphere_carrier.isOpenEmbedding_subtypeVal
  have hopenSlope : IsOpen {p : NonzeroSphere | nonzeroSlope p ≠ 1} :=
    (isClosed_singleton.preimage continuous_nonzeroSlope).isOpen_compl
  exact hopenEmbedding.isOpenMap _ hopenSlope

def trefoilCover (i : Fin 2) : Set SphereTorusComplement :=
  match i with
  | 0 => {p | ‖sphereSecond p.1‖ < 1 / 2 ∨ p.1 ∈ SphereGood}
  | 1 => {p | 1 / 2 < ‖sphereSecond p.1‖ ∨ p.1 ∈ SphereGood}

theorem trefoilCover_open (i : Fin 2) : IsOpen (trefoilCover i) := by
  fin_cases i
  · change IsOpen ({p : SphereTorusComplement | ‖sphereSecond p.1‖ < 1 / 2} ∪
      {p : SphereTorusComplement | p.1 ∈ SphereGood})
    exact (isOpen_lt
      (continuous_norm.comp (continuous_sphereSecond.comp continuous_subtype_val))
        continuous_const).union
      (isOpen_sphereGood.preimage continuous_subtype_val)
  · change IsOpen ({p : SphereTorusComplement | 1 / 2 < ‖sphereSecond p.1‖} ∪
      {p : SphereTorusComplement | p.1 ∈ SphereGood})
    exact (isOpen_lt continuous_const
      (continuous_norm.comp (continuous_sphereSecond.comp continuous_subtype_val))).union
      (isOpen_sphereGood.preimage continuous_subtype_val)

theorem trefoilCover_union : trefoilCover 0 ∪ trefoilCover 1 = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases hlt : ‖sphereSecond p.1‖ < 1 / 2
  · exact Or.inl (Or.inl hlt)
  by_cases hgt : 1 / 2 < ‖sphereSecond p.1‖
  · exact Or.inr (Or.inl hgt)
  have hsecond : ‖sphereSecond p.1‖ = 1 / 2 := by linarith
  have hsecondPos : 0 < ‖sphereSecond p.1‖ := hsecond.symm ▸ by norm_num
  have hw : sphereSecond p.1 ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hsecondPos)
  have hsphere := sphere_norm_sq p.1
  have hsqrt_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    have hs : (Real.sqrt 3) ^ 2 = 3 := by norm_num
    rw [div_pow, hs]
    norm_num
  have hfirstsq : ‖sphereFirst p.1‖ ^ 2 = 3 / 4 := by
    rw [hsecond] at hsphere
    norm_num at hsphere ⊢
    linarith
  have hfirst : ‖sphereFirst p.1‖ = Real.sqrt 3 / 2 := by
    nlinarith [norm_nonneg (sphereFirst p.1), sqrt_three_div_two_pos.le]
  have hz : sphereFirst p.1 ≠ 0 :=
    norm_ne_zero_iff.mp (hfirst.symm ▸ ne_of_gt sqrt_three_div_two_pos)
  have hslope : sphereSlope p.1 hz hw ≠ 1 := by
    intro hslope
    exact p.property (sphereTorusCurve_mem_of_coordinates p.1 hz hw hfirst hsecond hslope)
  have hgood : p.1 ∈ SphereGood := sphereGood_iff p.1 |>.2 ⟨hz, hw, hslope⟩
  exact Or.inl (Or.inr hgood)

theorem trefoilCover_overlap_iff (p : SphereTorusComplement) :
    p ∈ trefoilCover 0 ∧ p ∈ trefoilCover 1 ↔ p.1 ∈ SphereGood := by
  constructor
  · rintro ⟨h0, h1⟩
    rcases h0 with hlt | hgood
    · rcases h1 with hgt | hgood
      · linarith
      · exact hgood
    · exact hgood
  · intro hgood
    exact ⟨Or.inr hgood, Or.inr hgood⟩

def slopeCoordinates (phases : Circle × Circle) : Circle × Circle :=
  (phases.2 / phases.1, phases.1 ^ 3 / phases.2 ^ 2)

def slopeCoordinatesInv (coordinates : Circle × Circle) : Circle × Circle :=
  (coordinates.2 * coordinates.1 ^ 2, coordinates.2 * coordinates.1 ^ 3)

theorem slopeCoordinatesInv_left (phases : Circle × Circle) :
    slopeCoordinatesInv (slopeCoordinates phases) = phases := by
  rcases phases with ⟨u, q⟩
  apply Prod.ext
  · change (u ^ 3 / q ^ 2) * (q / u) ^ 2 = u
    apply Circle.coe_injective
    push_cast
    field_simp
  · change (u ^ 3 / q ^ 2) * (q / u) ^ 3 = q
    apply Circle.coe_injective
    push_cast
    field_simp

theorem slopeCoordinatesInv_right (coordinates : Circle × Circle) :
    slopeCoordinates (slopeCoordinatesInv coordinates) = coordinates := by
  rcases coordinates with ⟨tau, delta⟩
  apply Prod.ext
  · change (delta * tau ^ 3) / (delta * tau ^ 2) = tau
    apply Circle.coe_injective
    push_cast
    field_simp
  · change (delta * tau ^ 2) ^ 3 / (delta * tau ^ 3) ^ 2 = delta
    apply Circle.coe_injective
    push_cast
    field_simp

private theorem continuous_slopeCoordinates : Continuous slopeCoordinates := by
  exact ((continuous_snd.mul continuous_fst.inv).prodMk
    ((continuous_fst.pow 3).mul (continuous_snd.pow 2).inv))

private theorem continuous_slopeCoordinatesInv : Continuous slopeCoordinatesInv := by
  exact ((continuous_snd.mul (continuous_fst.pow 2)).prodMk
    (continuous_snd.mul (continuous_fst.pow 3)))

def slopeCoordinatesHomeomorph : Circle × Circle ≃ₜ Circle × Circle where
  toFun := slopeCoordinates
  invFun := slopeCoordinatesInv
  left_inv := slopeCoordinatesInv_left
  right_inv := slopeCoordinatesInv_right
  continuous_toFun := continuous_slopeCoordinates
  continuous_invFun := continuous_slopeCoordinatesInv

abbrev PuncturedCircle := {z : Circle // z ≠ 1}

def puncturedCircleToReal (z : PuncturedCircle) : ℝ :=
  (z.1 : ℂ).im / (1 - (z.1 : ℂ).re)

private theorem puncturedCircle_den_pos (z : PuncturedCircle) :
    0 < 1 - (z.1 : ℂ).re := by
  have hre := circle_re_le_one z.1
  have hne : (z.1 : ℂ).re ≠ 1 := by
    intro hreOne
    have himZero : (z.1 : ℂ).im = 0 := by
      have hsquare := circle_re_sq_add_im_sq z.1
      rw [hreOne] at hsquare
      nlinarith
    apply z.property
    apply Subtype.ext
    apply Complex.ext
    · simp [hreOne]
    · simp [himZero]
  exact sub_pos.mpr (lt_of_le_of_ne hre hne)

def realToPuncturedCircleValue (x : ℝ) : ℂ :=
  ⟨(x ^ 2 - 1) / (x ^ 2 + 1), 2 * x / (x ^ 2 + 1)⟩

theorem realToPuncturedCircleValue_norm (x : ℝ) :
    ‖realToPuncturedCircleValue x‖ = 1 := by
  have hden : x ^ 2 + 1 ≠ 0 := by positivity
  have hsq : ‖realToPuncturedCircleValue x‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [realToPuncturedCircleValue]
    field_simp
    ring
  nlinarith [norm_nonneg (realToPuncturedCircleValue x)]

def realToPuncturedCircle (x : ℝ) : PuncturedCircle :=
  ⟨⟨realToPuncturedCircleValue x,
      mem_sphere_zero_iff_norm.mpr (realToPuncturedCircleValue_norm x)⟩, by
    intro h
    have hre := congrArg (fun z : Circle => (z : ℂ).re) h
    change (x ^ 2 - 1) / (x ^ 2 + 1) = 1 at hre
    have hden : x ^ 2 + 1 ≠ 0 := by positivity
    field_simp at hre
    linarith⟩

theorem realToPuncturedCircle_left (z : PuncturedCircle) :
    realToPuncturedCircle (puncturedCircleToReal z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  apply Complex.ext
  · have hden := ne_of_gt (puncturedCircle_den_pos z)
    have hsquare := circle_re_sq_add_im_sq z.1
    change (((z.1 : ℂ).im / (1 - (z.1 : ℂ).re)) ^ 2 - 1) /
      (((z.1 : ℂ).im / (1 - (z.1 : ℂ).re)) ^ 2 + 1) = (z.1 : ℂ).re
    field_simp
    nlinarith
  · have hden := ne_of_gt (puncturedCircle_den_pos z)
    have hsquare := circle_re_sq_add_im_sq z.1
    change 2 * ((z.1 : ℂ).im / (1 - (z.1 : ℂ).re)) /
      (((z.1 : ℂ).im / (1 - (z.1 : ℂ).re)) ^ 2 + 1) = (z.1 : ℂ).im
    field_simp
    have hbracket : (z.1 : ℂ).im ^ 2 + (1 - (z.1 : ℂ).re) ^ 2 =
        2 * (1 - (z.1 : ℂ).re) := by nlinarith
    rw [hbracket]
    ring

theorem realToPuncturedCircle_right (x : ℝ) :
    puncturedCircleToReal (realToPuncturedCircle x) = x := by
  have hden : x ^ 2 + 1 ≠ 0 := by positivity
  change (2 * x / (x ^ 2 + 1)) /
    (1 - (x ^ 2 - 1) / (x ^ 2 + 1)) = x
  field_simp
  ring

private theorem continuous_puncturedCircleToReal : Continuous puncturedCircleToReal := by
  have hcircle : Continuous (fun z : PuncturedCircle => (z.1 : Circle)) :=
    continuous_subtype_val
  have hcomplex : Continuous (fun z : PuncturedCircle => ((z.1 : Circle) : ℂ)) :=
    continuous_subtype_val.comp hcircle
  exact ((Complex.continuous_im.comp hcomplex).div
    (continuous_const.sub
      (Complex.continuous_re.comp hcomplex))
    (fun z => ne_of_gt (puncturedCircle_den_pos z)))

private theorem continuous_realToPuncturedCircle : Continuous realToPuncturedCircle := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hre : Continuous (fun x : ℝ => (x ^ 2 - 1) / (x ^ 2 + 1)) :=
    ((continuous_id.pow 2).sub continuous_const).div
      ((continuous_id.pow 2).add continuous_const) (fun x => by positivity)
  have him : Continuous (fun x : ℝ => 2 * x / (x ^ 2 + 1)) :=
    (continuous_const.mul continuous_id).div
      ((continuous_id.pow 2).add continuous_const) (fun x => by positivity)
  have hcomplex := Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)
  convert hcomplex using 1
  funext x
  rw [Function.comp_apply, Complex.equivRealProdCLM_symm_apply]
  apply Complex.ext <;> simp only [realToPuncturedCircleValue, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, zero_add, add_zero]

def puncturedCircleHomeomorphReal : PuncturedCircle ≃ₜ ℝ where
  toFun := puncturedCircleToReal
  invFun := realToPuncturedCircle
  left_inv := realToPuncturedCircle_left
  right_inv := realToPuncturedCircle_right
  continuous_toFun := continuous_puncturedCircleToReal
  continuous_invFun := continuous_realToPuncturedCircle

theorem complexPhase_pos_smul (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : z ≠ 0)
    (hrz : r • z ≠ 0) : complexPhase (r • z) hrz = complexPhase z hz := by
  apply Subtype.ext
  rw [complexPhase_coe, complexPhase_coe, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  simp only [smul_smul]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  congr 1
  field_simp

theorem unmeridianPhase_pos_smul (r : ℝ) (hr : 0 < r) (w : ℂ) (hw : w ≠ 0)
    (hrw : r • w ≠ 0) :
    unmeridianPhase (r • w) hrw = unmeridianPhase w hw := by
  rw [unmeridianPhase, unmeridianPhase, complexPhase_pos_smul r hr w hw hrw]

theorem sphereGood_of_pos_smul {p q : Sphere3} (hgood : p ∈ SphereGood)
    (rz rw : ℝ) (hrz : 0 < rz) (hrw : 0 < rw)
    (hz : sphereFirst q = rz • sphereFirst p)
    (hw : sphereSecond q = rw • sphereSecond p) : q ∈ SphereGood := by
  rcases sphereGood_iff p |>.1 hgood with ⟨hpz, hpw, hslope⟩
  have hqz : sphereFirst q ≠ 0 := by rw [hz]; exact smul_ne_zero hrz.ne' hpz
  have hqw : sphereSecond q ≠ 0 := by rw [hw]; exact smul_ne_zero hrw.ne' hpw
  refine sphereGood_iff q |>.2 ⟨hqz, hqw, ?_⟩
  have hphaseZ : complexPhase (sphereFirst q) hqz = complexPhase (sphereFirst p) hpz := by
    simpa only [hz] using
      (complexPhase_pos_smul rz hrz (sphereFirst p) hpz
        (smul_ne_zero hrz.ne' hpz))
  have hphaseW : unmeridianPhase (sphereSecond q) hqw =
      unmeridianPhase (sphereSecond p) hpw := by
    simpa only [hw] using
      (unmeridianPhase_pos_smul rw hrw (sphereSecond p) hpw
        (smul_ne_zero hrw.ne' hpw))
  unfold sphereSlope
  rw [hphaseZ, hphaseW]
  exact hslope

theorem sphereGood_not_mem_range {p : Sphere3} (hgood : p ∈ SphereGood) :
    p ∉ Set.range sphereTorusCurve := by
  rintro ⟨t, rfl⟩
  rcases sphereGood_iff (sphereTorusCurve t) |>.1 hgood with ⟨hz, hw, hslope⟩
  apply hslope
  convert sphereTorusCurve_slope t using 1

theorem sphere_not_mem_range_of_second_norm_ne {p : Sphere3}
    (h : ‖sphereSecond p‖ ≠ 1 / 2) : p ∉ Set.range sphereTorusCurve := by
  rintro ⟨t, rfl⟩
  exact h (sphereTorusCurve_second_norm t)

theorem sphere_not_mem_range_of_first_norm_ne {p : Sphere3}
    (h : ‖sphereFirst p‖ ≠ Real.sqrt 3 / 2) : p ∉ Set.range sphereTorusCurve := by
  rintro ⟨t, rfl⟩
  exact h (sphereTorusCurve_first_norm t)

def firstCoreSphere (u : Circle) : Sphere3 :=
  ⟨c2 ((-u : Circle) : ℂ) 0, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖c2 ((-u : Circle) : ℂ) 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_succ, Circle.norm_coe]
    nlinarith [norm_nonneg (c2 ((-u : Circle) : ℂ) 0)]⟩

@[simp]
theorem firstCoreSphere_first (u : Circle) :
    sphereFirst (firstCoreSphere u) = ((-u : Circle) : ℂ) := by
  simp [sphereFirst, firstCoreSphere]

@[simp]
theorem firstCoreSphere_second (u : Circle) : sphereSecond (firstCoreSphere u) = 0 := by
  simp [sphereSecond, firstCoreSphere]

def firstCoreComplement (u : Circle) : SphereTorusComplement :=
  ⟨firstCoreSphere u, sphere_not_mem_range_of_second_norm_ne (by simp)⟩

abbrev TrefoilPiece (i : Fin 2) := Submission.VanKampen.CoverPiece trefoilCover i

theorem pieceZero_first_ne_zero (p : TrefoilPiece 0) : sphereFirst p.1.1 ≠ 0 := by
  intro hz
  have hsphere := sphere_norm_sq p.1.1
  rw [hz, norm_zero] at hsphere
  norm_num at hsphere
  have hwNorm : ‖sphereSecond p.1.1‖ = 1 := by
    rcases hsphere with hsphere | hsphere
    · exact hsphere
    · linarith [norm_nonneg (sphereSecond p.1.1)]
  rcases p.property with hlt | hgood
  · rw [hwNorm] at hlt
    norm_num at hlt
  · rcases sphereGood_iff p.1.1 |>.1 hgood with ⟨hfirst, _, _⟩
    exact hfirst hz

def pieceZeroToCircle (p : TrefoilPiece 0) : Circle :=
  -(complexPhase (sphereFirst p.1.1) (pieceZero_first_ne_zero p))

def pieceZeroFromCircle (u : Circle) : TrefoilPiece 0 :=
  ⟨firstCoreComplement u, Or.inl (by
    change ‖sphereSecond (firstCoreSphere u)‖ < 1 / 2
    rw [firstCoreSphere_second, norm_zero]
    norm_num)⟩

theorem pieceZeroToFrom (u : Circle) : pieceZeroToCircle (pieceZeroFromCircle u) = u := by
  change -(complexPhase (sphereFirst (firstCoreSphere u)) _) = u
  simp only [firstCoreSphere_first]
  apply Circle.coe_injective
  change -((complexPhase (((-u : Circle) : ℂ)) _ : Circle) : ℂ) = (u : ℂ)
  rw [complexPhase_coe]
  have hnorm : ‖(((-u : Circle) : ℂ))‖ = 1 := Circle.norm_coe (-u)
  rw [hnorm, inv_one, one_smul]
  simp

def pieceZeroCoeff (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) : ℝ :=
  Real.sqrt (1 - (s : ℝ) ^ 2 * ‖sphereSecond p.1.1‖ ^ 2) /
    ‖sphereFirst p.1.1‖

theorem pieceZero_radicand_nonneg (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) :
    0 ≤ 1 - (s : ℝ) ^ 2 * ‖sphereSecond p.1.1‖ ^ 2 := by
  have hsphere := sphere_norm_sq p.1.1
  have hs0 : 0 ≤ (s : ℝ) := s.property.1
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  have hsq : (s : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hn : 0 ≤ ‖sphereSecond p.1.1‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hsq hn]

theorem pieceZero_radicand_pos (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) :
    0 < 1 - (s : ℝ) ^ 2 * ‖sphereSecond p.1.1‖ ^ 2 := by
  have hsphere := sphere_norm_sq p.1.1
  have hzpos : 0 < ‖sphereFirst p.1.1‖ :=
    norm_pos_iff.mpr (pieceZero_first_ne_zero p)
  have hs0 : 0 ≤ (s : ℝ) := s.property.1
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  have hsq : (s : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hn : 0 ≤ ‖sphereSecond p.1.1‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hsq hn]

theorem pieceZeroCoeff_pos (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) :
    0 < pieceZeroCoeff s p := by
  exact div_pos (Real.sqrt_pos.2 (pieceZero_radicand_pos s p))
    (norm_pos_iff.mpr (pieceZero_first_ne_zero p))

def pieceZeroRadialSphere (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) : Sphere3 :=
  ⟨c2 (pieceZeroCoeff s p • sphereFirst p.1.1)
      ((s : ℝ) • sphereSecond p.1.1), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hfirst : ‖pieceZeroCoeff s p • sphereFirst p.1.1‖ =
        Real.sqrt (1 - (s : ℝ) ^ 2 * ‖sphereSecond p.1.1‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pieceZeroCoeff_pos s p),
        pieceZeroCoeff]
      field_simp [norm_ne_zero_iff.mpr (pieceZero_first_ne_zero p)]
    have hsecond : ‖(s : ℝ) • sphereSecond p.1.1‖ =
        (s : ℝ) * ‖sphereSecond p.1.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
    have hsq : ‖c2 (pieceZeroCoeff s p • sphereFirst p.1.1)
        ((s : ℝ) • sphereSecond p.1.1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [show (∑ x : Fin 2, ‖(c2 (pieceZeroCoeff s p • sphereFirst p.1.1)
          ((s : ℝ) • sphereSecond p.1.1)).ofLp x‖ ^ 2) =
          ‖pieceZeroCoeff s p • sphereFirst p.1.1‖ ^ 2 +
            ‖(s : ℝ) • sphereSecond p.1.1‖ ^ 2 by
        simp [Fin.sum_univ_succ]]
      rw [hfirst, hsecond]
      rw [Real.sq_sqrt (pieceZero_radicand_nonneg s p)]
      ring
    nlinarith [norm_nonneg (c2 (pieceZeroCoeff s p • sphereFirst p.1.1)
      ((s : ℝ) • sphereSecond p.1.1))]⟩

@[simp]
theorem pieceZeroRadialSphere_first (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) :
    sphereFirst (pieceZeroRadialSphere s p) =
      pieceZeroCoeff s p • sphereFirst p.1.1 := by
  simp [sphereFirst, pieceZeroRadialSphere]

@[simp]
theorem pieceZeroRadialSphere_second (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) :
    sphereSecond (pieceZeroRadialSphere s p) = (s : ℝ) • sphereSecond p.1.1 := by
  simp [sphereSecond, pieceZeroRadialSphere]

theorem pieceZeroRadialSphere_second_norm (s : Set.Icc (0 : ℝ) 1)
    (p : TrefoilPiece 0) :
    ‖sphereSecond (pieceZeroRadialSphere s p)‖ =
      (s : ℝ) * ‖sphereSecond p.1.1‖ := by
  rw [pieceZeroRadialSphere_second, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg s.property.1]

theorem pieceZeroRadial_good (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0)
    (hs : 0 < (s : ℝ)) (hgood : p.1.1 ∈ SphereGood) :
    pieceZeroRadialSphere s p ∈ SphereGood := by
  exact sphereGood_of_pos_smul hgood (pieceZeroCoeff s p) (s : ℝ)
    (pieceZeroCoeff_pos s p) hs (pieceZeroRadialSphere_first s p)
    (pieceZeroRadialSphere_second s p)

theorem pieceZeroRadial_cover (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) :
    ‖sphereSecond (pieceZeroRadialSphere s p)‖ < 1 / 2 ∨
      pieceZeroRadialSphere s p ∈ SphereGood := by
  rw [pieceZeroRadialSphere_second_norm]
  by_cases hlt : (s : ℝ) * ‖sphereSecond p.1.1‖ < 1 / 2
  · exact Or.inl hlt
  · right
    have hs : 0 < (s : ℝ) := by
      by_contra hs
      have hs0 : (s : ℝ) = 0 := le_antisymm (not_lt.mp hs) s.property.1
      rw [hs0, zero_mul] at hlt
      exact hlt (by norm_num)
    rcases p.property with horiginal | hgood
    · exfalso
      have hle : (s : ℝ) * ‖sphereSecond p.1.1‖ ≤ ‖sphereSecond p.1.1‖ := by
        nlinarith [s.property.2, norm_nonneg (sphereSecond p.1.1)]
      linarith
    · exact pieceZeroRadial_good s p hs hgood

def pieceZeroRadialComplement (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) :
    SphereTorusComplement :=
  ⟨pieceZeroRadialSphere s p, by
    rcases pieceZeroRadial_cover s p with hlt | hgood
    · exact sphere_not_mem_range_of_second_norm_ne (ne_of_lt hlt)
    · exact sphereGood_not_mem_range hgood⟩

def pieceZeroRadial (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 0) : TrefoilPiece 0 :=
  ⟨pieceZeroRadialComplement s p, pieceZeroRadial_cover s p⟩

theorem continuous_c2 {X : Type*} [TopologicalSpace X] {z w : X → ℂ}
    (hz : Continuous z) (hw : Continuous w) : Continuous (fun x => c2 (z x) (w x)) := by
  let f : X → Fin 2 → ℂ := fun x i => if i = 0 then z x else w x
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa [f] using hz
    · simpa [f] using hw
  have hcontinuous :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.continuous.comp hf
  convert hcontinuous using 1
  funext x
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [f]

private theorem continuous_pieceZeroCoeff :
    Continuous (Function.uncurry pieceZeroCoeff) := by
  let hs : Set.Icc (0 : ℝ) 1 × TrefoilPiece 0 → ℝ := fun p => (p.1 : ℝ)
  let hz : Set.Icc (0 : ℝ) 1 × TrefoilPiece 0 → ℂ :=
    fun p => sphereFirst p.2.1.1
  let hw : Set.Icc (0 : ℝ) 1 × TrefoilPiece 0 → ℂ :=
    fun p => sphereSecond p.2.1.1
  have hcs : Continuous hs := continuous_subtype_val.comp continuous_fst
  have hcz : Continuous hz := continuous_sphereFirst.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hcw : Continuous hw := continuous_sphereSecond.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hrad : Continuous (fun p : Set.Icc (0 : ℝ) 1 × TrefoilPiece 0 =>
      1 - hs p ^ 2 * ‖hw p‖ ^ 2) :=
    continuous_const.sub ((hcs.pow 2).mul ((continuous_norm.comp hcw).pow 2))
  exact (Real.continuous_sqrt.comp hrad).div (continuous_norm.comp hcz)
    (fun p => norm_ne_zero_iff.mpr (pieceZero_first_ne_zero p.2))

private theorem continuous_pieceZeroRadialSphere :
    Continuous (Function.uncurry pieceZeroRadialSphere) := by
  apply Continuous.subtype_mk
  let hz : Set.Icc (0 : ℝ) 1 × TrefoilPiece 0 → ℂ :=
    fun p => sphereFirst p.2.1.1
  let hw : Set.Icc (0 : ℝ) 1 × TrefoilPiece 0 → ℂ :=
    fun p => sphereSecond p.2.1.1
  have hcz : Continuous hz := continuous_sphereFirst.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hcw : Continuous hw := continuous_sphereSecond.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  exact continuous_c2 (continuous_pieceZeroCoeff.smul hcz)
    ((continuous_subtype_val.comp continuous_fst).smul hcw)

private theorem continuous_pieceZeroRadial :
    Continuous (Function.uncurry pieceZeroRadial) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_pieceZeroRadialSphere

theorem pieceZeroCoeff_zero (p : TrefoilPiece 0) : pieceZeroCoeff 0 p =
    ‖sphereFirst p.1.1‖⁻¹ := by
  simp [pieceZeroCoeff]

theorem pieceZeroCoeff_one (p : TrefoilPiece 0) : pieceZeroCoeff 1 p = 1 := by
  have hsphere := sphere_norm_sq p.1.1
  have hznonneg : 0 ≤ ‖sphereFirst p.1.1‖ := norm_nonneg _
  have hzpos : 0 < ‖sphereFirst p.1.1‖ := norm_pos_iff.mpr (pieceZero_first_ne_zero p)
  rw [pieceZeroCoeff]
  norm_num
  have hinside : 1 - ‖sphereSecond p.1.1‖ ^ 2 = ‖sphereFirst p.1.1‖ ^ 2 := by
    linarith
  rw [hinside, Real.sqrt_sq hznonneg]
  exact div_self hzpos.ne'

theorem pieceZeroRadial_zero (p : TrefoilPiece 0) :
    pieceZeroRadial 0 p = pieceZeroFromCircle (pieceZeroToCircle p) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change sphereFirst (pieceZeroRadialSphere 0 p) =
      sphereFirst (firstCoreSphere (pieceZeroToCircle p))
    rw [pieceZeroRadialSphere_first, pieceZeroCoeff_zero, firstCoreSphere_first]
    rw [show -pieceZeroToCircle p = complexPhase (sphereFirst p.1.1)
      (pieceZero_first_ne_zero p) by simp [pieceZeroToCircle]]
    rfl
  · change sphereSecond (pieceZeroRadialSphere 0 p) =
      sphereSecond (firstCoreSphere (pieceZeroToCircle p))
    rw [pieceZeroRadialSphere_second, firstCoreSphere_second]
    simp

theorem pieceZeroRadial_one (p : TrefoilPiece 0) : pieceZeroRadial 1 p = p := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change sphereFirst (pieceZeroRadialSphere 1 p) = sphereFirst p.1.1
    rw [pieceZeroRadialSphere_first, pieceZeroCoeff_one, one_smul]
  · change sphereSecond (pieceZeroRadialSphere 1 p) = sphereSecond p.1.1
    rw [pieceZeroRadialSphere_second]
    simp

def pieceZeroToCircleMap : C(TrefoilPiece 0, Circle) :=
  ⟨pieceZeroToCircle, by
    apply Continuous.neg
    apply Continuous.subtype_mk
    change Continuous (fun p : TrefoilPiece 0 =>
      ‖sphereFirst p.1.1‖⁻¹ • sphereFirst p.1.1)
    have hz : Continuous (fun p : TrefoilPiece 0 => sphereFirst p.1.1) :=
      continuous_sphereFirst.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact ((continuous_norm.comp hz).inv₀
      (fun p => norm_ne_zero_iff.mpr (pieceZero_first_ne_zero p))).smul hz⟩

def pieceZeroFromCircleMap : C(Circle, TrefoilPiece 0) :=
  ⟨pieceZeroFromCircle, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_c2 (continuous_subtype_val.neg) continuous_const⟩

def pieceZeroRadialHomotopy :
    (pieceZeroFromCircleMap.comp pieceZeroToCircleMap).Homotopy
      (ContinuousMap.id (TrefoilPiece 0)) :=
  ContinuousMap.Homotopy.mk
    ⟨Function.uncurry pieceZeroRadial, continuous_pieceZeroRadial⟩
    pieceZeroRadial_zero pieceZeroRadial_one

def pieceZeroSectionHomotopy :
    (pieceZeroToCircleMap.comp pieceZeroFromCircleMap).Homotopy
      (ContinuousMap.id Circle) :=
  ContinuousMap.Homotopy.mk
    ⟨fun p => p.2, continuous_snd⟩
    (fun u => (pieceZeroToFrom u).symm) (fun _ => rfl)

def pieceZeroCircleHomotopyEquiv : TrefoilPiece 0 ≃ₕ Circle where
  toFun := pieceZeroToCircleMap
  invFun := pieceZeroFromCircleMap
  left_inv := ⟨pieceZeroRadialHomotopy⟩
  right_inv := ⟨pieceZeroSectionHomotopy⟩

def secondCoreSphere (u : Circle) : Sphere3 :=
  ⟨c2 0 ((meridianHomeomorph (-u) : Circle) : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖c2 0 ((meridianHomeomorph (-u) : Circle) : ℂ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_succ, Circle.norm_coe]
    nlinarith [norm_nonneg (c2 0 ((meridianHomeomorph (-u) : Circle) : ℂ))]⟩

@[simp]
theorem secondCoreSphere_first (u : Circle) : sphereFirst (secondCoreSphere u) = 0 := by
  simp [sphereFirst, secondCoreSphere]

@[simp]
theorem secondCoreSphere_second (u : Circle) :
    sphereSecond (secondCoreSphere u) = ((meridianHomeomorph (-u) : Circle) : ℂ) := by
  simp [sphereSecond, secondCoreSphere]

def secondCoreComplement (u : Circle) : SphereTorusComplement :=
  ⟨secondCoreSphere u, sphere_not_mem_range_of_first_norm_ne (by
    rw [secondCoreSphere_first, norm_zero]
    exact ne_of_lt sqrt_three_div_two_pos)⟩

theorem pieceOne_second_ne_zero (p : TrefoilPiece 1) : sphereSecond p.1.1 ≠ 0 := by
  rcases p.property with hgt | hgood
  · exact norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num) hgt))
  · rcases sphereGood_iff p.1.1 |>.1 hgood with ⟨_, hsecond, _⟩
    exact hsecond

def pieceOneToCircle (p : TrefoilPiece 1) : Circle :=
  -(unmeridianPhase (sphereSecond p.1.1) (pieceOne_second_ne_zero p))

def pieceOneFromCircle (u : Circle) : TrefoilPiece 1 :=
  ⟨secondCoreComplement u, Or.inl (by
    change 1 / 2 < ‖sphereSecond (secondCoreSphere u)‖
    rw [secondCoreSphere_second, Circle.norm_coe]
    norm_num)⟩

theorem pieceOneToFrom (u : Circle) : pieceOneToCircle (pieceOneFromCircle u) = u := by
  unfold pieceOneToCircle
  change -(unmeridianPhase (sphereSecond (secondCoreSphere u)) _) = u
  have hv : ((meridianHomeomorph (-u) : Circle) : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  have hphase : unmeridianPhase ((meridianHomeomorph (-u) : Circle) : ℂ) hv = -u := by
    rw [unmeridianPhase]
    have hcomplexPhase : complexPhase ((meridianHomeomorph (-u) : Circle) : ℂ) hv =
        meridianHomeomorph (-u) := by
      apply Circle.coe_injective
      rw [complexPhase_coe, Circle.norm_coe, inv_one, one_smul]
    rw [hcomplexPhase]
    exact meridianHomeomorph.symm_apply_apply (-u)
  simpa only [secondCoreSphere_second, neg_neg] using congrArg Neg.neg hphase

def pieceOneCoeff (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) : ℝ :=
  Real.sqrt (1 - (s : ℝ) ^ 2 * ‖sphereFirst p.1.1‖ ^ 2) /
    ‖sphereSecond p.1.1‖

theorem pieceOne_radicand_nonneg (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) :
    0 ≤ 1 - (s : ℝ) ^ 2 * ‖sphereFirst p.1.1‖ ^ 2 := by
  have hsphere := sphere_norm_sq p.1.1
  have hs0 : 0 ≤ (s : ℝ) := s.property.1
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  have hsq : (s : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hn : 0 ≤ ‖sphereFirst p.1.1‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hsq hn]

theorem pieceOne_radicand_pos (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) :
    0 < 1 - (s : ℝ) ^ 2 * ‖sphereFirst p.1.1‖ ^ 2 := by
  have hsphere := sphere_norm_sq p.1.1
  have hwpos : 0 < ‖sphereSecond p.1.1‖ :=
    norm_pos_iff.mpr (pieceOne_second_ne_zero p)
  have hs0 : 0 ≤ (s : ℝ) := s.property.1
  have hs1 : (s : ℝ) ≤ 1 := s.property.2
  have hsq : (s : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hn : 0 ≤ ‖sphereFirst p.1.1‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hsq hn]

theorem pieceOneCoeff_pos (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) :
    0 < pieceOneCoeff s p := by
  exact div_pos (Real.sqrt_pos.2 (pieceOne_radicand_pos s p))
    (norm_pos_iff.mpr (pieceOne_second_ne_zero p))

def pieceOneRadialSphere (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) : Sphere3 :=
  ⟨c2 ((s : ℝ) • sphereFirst p.1.1)
      (pieceOneCoeff s p • sphereSecond p.1.1), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hfirst : ‖(s : ℝ) • sphereFirst p.1.1‖ =
        (s : ℝ) * ‖sphereFirst p.1.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
    have hsecond : ‖pieceOneCoeff s p • sphereSecond p.1.1‖ =
        Real.sqrt (1 - (s : ℝ) ^ 2 * ‖sphereFirst p.1.1‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pieceOneCoeff_pos s p), pieceOneCoeff]
      field_simp [norm_ne_zero_iff.mpr (pieceOne_second_ne_zero p)]
    have hsq : ‖c2 ((s : ℝ) • sphereFirst p.1.1)
        (pieceOneCoeff s p • sphereSecond p.1.1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [show (∑ x : Fin 2, ‖(c2 ((s : ℝ) • sphereFirst p.1.1)
          (pieceOneCoeff s p • sphereSecond p.1.1)).ofLp x‖ ^ 2) =
          ‖(s : ℝ) • sphereFirst p.1.1‖ ^ 2 +
            ‖pieceOneCoeff s p • sphereSecond p.1.1‖ ^ 2 by
        simp [Fin.sum_univ_succ]]
      rw [hfirst, hsecond, Real.sq_sqrt (pieceOne_radicand_nonneg s p)]
      ring
    nlinarith [norm_nonneg (c2 ((s : ℝ) • sphereFirst p.1.1)
      (pieceOneCoeff s p • sphereSecond p.1.1))]⟩

@[simp]
theorem pieceOneRadialSphere_first (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) :
    sphereFirst (pieceOneRadialSphere s p) = (s : ℝ) • sphereFirst p.1.1 := by
  simp [sphereFirst, pieceOneRadialSphere]

@[simp]
theorem pieceOneRadialSphere_second (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) :
    sphereSecond (pieceOneRadialSphere s p) =
      pieceOneCoeff s p • sphereSecond p.1.1 := by
  simp [sphereSecond, pieceOneRadialSphere]

theorem pieceOneRadial_cover (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) :
    1 / 2 < ‖sphereSecond (pieceOneRadialSphere s p)‖ ∨
      pieceOneRadialSphere s p ∈ SphereGood := by
  rcases p.property with hgt | hgood
  · left
    have horiginal := sphere_norm_sq p.1.1
    have hnew := sphere_norm_sq (pieceOneRadialSphere s p)
    rw [pieceOneRadialSphere_first] at hnew
    have hscaled : ‖(s : ℝ) • sphereFirst p.1.1‖ =
        (s : ℝ) * ‖sphereFirst p.1.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1]
    rw [hscaled] at hnew
    have hs0 : 0 ≤ (s : ℝ) := s.property.1
    have hs1 : (s : ℝ) ≤ 1 := s.property.2
    have hz0 : 0 ≤ ‖sphereFirst p.1.1‖ := norm_nonneg _
    have hw0 : 0 ≤ ‖sphereSecond p.1.1‖ := norm_nonneg _
    have hneww0 : 0 ≤ ‖sphereSecond (pieceOneRadialSphere s p)‖ := norm_nonneg _
    have hsquare : (s : ℝ) ^ 2 ≤ 1 := by nlinarith
    have hscaledSquare : ((s : ℝ) * ‖sphereFirst p.1.1‖) ^ 2 ≤
        ‖sphereFirst p.1.1‖ ^ 2 := by
      calc
        ((s : ℝ) * ‖sphereFirst p.1.1‖) ^ 2 =
            (s : ℝ) ^ 2 * ‖sphereFirst p.1.1‖ ^ 2 := by ring
        _ ≤ 1 * ‖sphereFirst p.1.1‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
        _ = ‖sphereFirst p.1.1‖ ^ 2 := one_mul _
    nlinarith
  · by_cases hs0 : (s : ℝ) = 0
    · left
      have hsphere := sphere_norm_sq (pieceOneRadialSphere s p)
      rw [pieceOneRadialSphere_first, hs0, zero_smul, norm_zero] at hsphere
      nlinarith [norm_nonneg (sphereSecond (pieceOneRadialSphere s p))]
    · right
      have hs : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs0)
      exact sphereGood_of_pos_smul hgood (s : ℝ) (pieceOneCoeff s p) hs
        (pieceOneCoeff_pos s p) (pieceOneRadialSphere_first s p)
        (pieceOneRadialSphere_second s p)

def pieceOneRadialComplement (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) :
    SphereTorusComplement :=
  ⟨pieceOneRadialSphere s p, by
    rcases pieceOneRadial_cover s p with hgt | hgood
    · exact sphere_not_mem_range_of_second_norm_ne (ne_of_gt hgt)
    · exact sphereGood_not_mem_range hgood⟩

def pieceOneRadial (s : Set.Icc (0 : ℝ) 1) (p : TrefoilPiece 1) : TrefoilPiece 1 :=
  ⟨pieceOneRadialComplement s p, pieceOneRadial_cover s p⟩

private theorem continuous_pieceOneCoeff :
    Continuous (Function.uncurry pieceOneCoeff) := by
  let hs : Set.Icc (0 : ℝ) 1 × TrefoilPiece 1 → ℝ := fun p => (p.1 : ℝ)
  let hz : Set.Icc (0 : ℝ) 1 × TrefoilPiece 1 → ℂ :=
    fun p => sphereFirst p.2.1.1
  let hw : Set.Icc (0 : ℝ) 1 × TrefoilPiece 1 → ℂ :=
    fun p => sphereSecond p.2.1.1
  have hcs : Continuous hs := continuous_subtype_val.comp continuous_fst
  have hcz : Continuous hz := continuous_sphereFirst.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hcw : Continuous hw := continuous_sphereSecond.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hrad : Continuous (fun p : Set.Icc (0 : ℝ) 1 × TrefoilPiece 1 =>
      1 - hs p ^ 2 * ‖hz p‖ ^ 2) :=
    continuous_const.sub ((hcs.pow 2).mul ((continuous_norm.comp hcz).pow 2))
  exact (Real.continuous_sqrt.comp hrad).div (continuous_norm.comp hcw)
    (fun p => norm_ne_zero_iff.mpr (pieceOne_second_ne_zero p.2))

private theorem continuous_pieceOneRadialSphere :
    Continuous (Function.uncurry pieceOneRadialSphere) := by
  apply Continuous.subtype_mk
  let hz : Set.Icc (0 : ℝ) 1 × TrefoilPiece 1 → ℂ :=
    fun p => sphereFirst p.2.1.1
  let hw : Set.Icc (0 : ℝ) 1 × TrefoilPiece 1 → ℂ :=
    fun p => sphereSecond p.2.1.1
  have hcz : Continuous hz := continuous_sphereFirst.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hcw : Continuous hw := continuous_sphereSecond.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  exact continuous_c2 ((continuous_subtype_val.comp continuous_fst).smul hcz)
    (continuous_pieceOneCoeff.smul hcw)

private theorem continuous_pieceOneRadial :
    Continuous (Function.uncurry pieceOneRadial) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_pieceOneRadialSphere

theorem pieceOneCoeff_zero (p : TrefoilPiece 1) : pieceOneCoeff 0 p =
    ‖sphereSecond p.1.1‖⁻¹ := by
  simp [pieceOneCoeff]

theorem pieceOneCoeff_one (p : TrefoilPiece 1) : pieceOneCoeff 1 p = 1 := by
  have hsphere := sphere_norm_sq p.1.1
  have hwnonneg : 0 ≤ ‖sphereSecond p.1.1‖ := norm_nonneg _
  have hwpos : 0 < ‖sphereSecond p.1.1‖ :=
    norm_pos_iff.mpr (pieceOne_second_ne_zero p)
  rw [pieceOneCoeff]
  norm_num
  have hinside : 1 - ‖sphereFirst p.1.1‖ ^ 2 = ‖sphereSecond p.1.1‖ ^ 2 := by
    linarith
  rw [hinside, Real.sqrt_sq hwnonneg]
  exact div_self hwpos.ne'

theorem pieceOneRadial_zero (p : TrefoilPiece 1) :
    pieceOneRadial 0 p = pieceOneFromCircle (pieceOneToCircle p) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change sphereFirst (pieceOneRadialSphere 0 p) =
      sphereFirst (secondCoreSphere (pieceOneToCircle p))
    rw [pieceOneRadialSphere_first, secondCoreSphere_first]
    simp
  · change sphereSecond (pieceOneRadialSphere 0 p) =
      sphereSecond (secondCoreSphere (pieceOneToCircle p))
    rw [pieceOneRadialSphere_second, pieceOneCoeff_zero, secondCoreSphere_second]
    have hcircle : -pieceOneToCircle p =
        unmeridianPhase (sphereSecond p.1.1) (pieceOne_second_ne_zero p) := by
      simp [pieceOneToCircle]
    rw [hcircle, unmeridianPhase, meridianHomeomorph.apply_symm_apply]
    rfl

theorem pieceOneRadial_one (p : TrefoilPiece 1) : pieceOneRadial 1 p = p := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change sphereFirst (pieceOneRadialSphere 1 p) = sphereFirst p.1.1
    rw [pieceOneRadialSphere_first]
    simp
  · change sphereSecond (pieceOneRadialSphere 1 p) = sphereSecond p.1.1
    rw [pieceOneRadialSphere_second, pieceOneCoeff_one, one_smul]

def pieceOneToCircleMap : C(TrefoilPiece 1, Circle) :=
  ⟨pieceOneToCircle, by
    apply Continuous.neg
    exact meridianHomeomorph.symm.continuous.comp (by
      apply Continuous.subtype_mk
      change Continuous (fun p : TrefoilPiece 1 =>
        ‖sphereSecond p.1.1‖⁻¹ • sphereSecond p.1.1)
      have hw : Continuous (fun p : TrefoilPiece 1 => sphereSecond p.1.1) :=
        continuous_sphereSecond.comp
          (continuous_subtype_val.comp continuous_subtype_val)
      exact ((continuous_norm.comp hw).inv₀
        (fun p => norm_ne_zero_iff.mpr (pieceOne_second_ne_zero p))).smul hw)⟩

def pieceOneFromCircleMap : C(Circle, TrefoilPiece 1) :=
  ⟨pieceOneFromCircle, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_c2 continuous_const
      (continuous_subtype_val.comp
        (meridianHomeomorph.continuous.comp continuous_id.neg))⟩

def pieceOneRadialHomotopy :
    (pieceOneFromCircleMap.comp pieceOneToCircleMap).Homotopy
      (ContinuousMap.id (TrefoilPiece 1)) :=
  ContinuousMap.Homotopy.mk
    ⟨Function.uncurry pieceOneRadial, continuous_pieceOneRadial⟩
    pieceOneRadial_zero pieceOneRadial_one

def pieceOneSectionHomotopy :
    (pieceOneToCircleMap.comp pieceOneFromCircleMap).Homotopy
      (ContinuousMap.id Circle) :=
  ContinuousMap.Homotopy.mk
    ⟨fun p => p.2, continuous_snd⟩
    (fun u => (pieceOneToFrom u).symm) (fun _ => rfl)

def pieceOneCircleHomotopyEquiv : TrefoilPiece 1 ≃ₕ Circle where
  toFun := pieceOneToCircleMap
  invFun := pieceOneFromCircleMap
  left_inv := ⟨pieceOneRadialHomotopy⟩
  right_inv := ⟨pieceOneSectionHomotopy⟩

abbrev TrefoilOverlap := Submission.VanKampen.CoverOverlap trefoilCover

theorem overlap_good (p : TrefoilOverlap) : p.1.1 ∈ SphereGood :=
  trefoilCover_overlap_iff p.1 |>.1 p.property

theorem overlap_first_ne_zero (p : TrefoilOverlap) : sphereFirst p.1.1 ≠ 0 := by
  rcases sphereGood_iff p.1.1 |>.1 (overlap_good p) with ⟨hz, _, _⟩
  exact hz

theorem overlap_second_ne_zero (p : TrefoilOverlap) : sphereSecond p.1.1 ≠ 0 := by
  rcases sphereGood_iff p.1.1 |>.1 (overlap_good p) with ⟨_, hw, _⟩
  exact hw

def overlapRadius (p : TrefoilOverlap) : Set.Ioo (0 : ℝ) 1 :=
  ⟨‖sphereSecond p.1.1‖, norm_pos_iff.mpr (overlap_second_ne_zero p), by
    have hsphere := sphere_norm_sq p.1.1
    have hzpos : 0 < ‖sphereFirst p.1.1‖ :=
      norm_pos_iff.mpr (overlap_first_ne_zero p)
    nlinarith [norm_nonneg (sphereSecond p.1.1)]⟩

def overlapFirstPhase (p : TrefoilOverlap) : Circle :=
  complexPhase (sphereFirst p.1.1) (overlap_first_ne_zero p)

def overlapSecondPhase (p : TrefoilOverlap) : Circle :=
  unmeridianPhase (sphereSecond p.1.1) (overlap_second_ne_zero p)

def overlapTau (p : TrefoilOverlap) : Circle :=
  overlapSecondPhase p / overlapFirstPhase p

def overlapDeltaValue (p : TrefoilOverlap) : Circle :=
  overlapFirstPhase p ^ 3 / overlapSecondPhase p ^ 2

theorem overlapDeltaValue_ne_one (p : TrefoilOverlap) : overlapDeltaValue p ≠ 1 := by
  rcases sphereGood_iff p.1.1 |>.1 (overlap_good p) with ⟨_, _, hslope⟩
  exact hslope

def overlapDelta (p : TrefoilOverlap) : PuncturedCircle :=
  ⟨overlapDeltaValue p, overlapDeltaValue_ne_one p⟩

abbrev OverlapCoordinates := Set.Ioo (0 : ℝ) 1 × (Circle × PuncturedCircle)

def overlapCoordinates (p : TrefoilOverlap) : OverlapCoordinates :=
  (overlapRadius p, overlapTau p, overlapDelta p)

def overlapCoordinateFirstPhase (coordinates : OverlapCoordinates) : Circle :=
  coordinates.2.2.1 * coordinates.2.1 ^ 2

def overlapCoordinateSecondPhase (coordinates : OverlapCoordinates) : Circle :=
  coordinates.2.2.1 * coordinates.2.1 ^ 3

def overlapCoordinatesSphere (coordinates : OverlapCoordinates) : Sphere3 :=
  ⟨c2 (Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) •
        (overlapCoordinateFirstPhase coordinates : ℂ))
      ((coordinates.1 : ℝ) •
        ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hr0 : 0 ≤ (coordinates.1 : ℝ) := le_of_lt coordinates.1.property.1
    have hr1 : (coordinates.1 : ℝ) ≤ 1 := le_of_lt coordinates.1.property.2
    have hrad : 0 ≤ 1 - (coordinates.1 : ℝ) ^ 2 := by nlinarith
    have hfirst : ‖Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) •
        (overlapCoordinateFirstPhase coordinates : ℂ)‖ =
        Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Circle.norm_coe, mul_one]
    have hsecond : ‖(coordinates.1 : ℝ) •
        ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ)‖ =
        (coordinates.1 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0, Circle.norm_coe, mul_one]
    have hsq : ‖c2 (Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) •
          (overlapCoordinateFirstPhase coordinates : ℂ))
        ((coordinates.1 : ℝ) •
          ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [show (∑ i : Fin 2, ‖(c2
          (Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) •
            (overlapCoordinateFirstPhase coordinates : ℂ))
          ((coordinates.1 : ℝ) •
            ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ))).ofLp i‖ ^ 2) =
          ‖Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) •
            (overlapCoordinateFirstPhase coordinates : ℂ)‖ ^ 2 +
          ‖(coordinates.1 : ℝ) •
            ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ)‖ ^ 2 by
        simp [Fin.sum_univ_succ]]
      rw [hfirst, hsecond, Real.sq_sqrt hrad]
      ring
    nlinarith [norm_nonneg (c2
      (Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) •
        (overlapCoordinateFirstPhase coordinates : ℂ))
      ((coordinates.1 : ℝ) •
        ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ)))]⟩

@[simp]
theorem overlapCoordinatesSphere_first (coordinates : OverlapCoordinates) :
    sphereFirst (overlapCoordinatesSphere coordinates) =
      Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) •
        (overlapCoordinateFirstPhase coordinates : ℂ) := by
  simp [sphereFirst, overlapCoordinatesSphere]

@[simp]
theorem overlapCoordinatesSphere_second (coordinates : OverlapCoordinates) :
    sphereSecond (overlapCoordinatesSphere coordinates) =
      (coordinates.1 : ℝ) •
        ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ) := by
  simp [sphereSecond, overlapCoordinatesSphere]

theorem overlapCoordinates_first_coeff_pos (coordinates : OverlapCoordinates) :
    0 < Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) := by
  apply Real.sqrt_pos.2
  nlinarith [coordinates.1.property.1, coordinates.1.property.2]

theorem complexPhase_circle_coe (u : Circle) (hu : (u : ℂ) ≠ 0) :
    complexPhase (u : ℂ) hu = u := by
  apply Circle.coe_injective
  rw [complexPhase_coe, Circle.norm_coe, inv_one, one_smul]

theorem unmeridianPhase_meridian_coe (q : Circle)
    (hq : ((meridianHomeomorph q : Circle) : ℂ) ≠ 0) :
    unmeridianPhase ((meridianHomeomorph q : Circle) : ℂ) hq = q := by
  rw [unmeridianPhase, complexPhase_circle_coe]
  exact meridianHomeomorph.symm_apply_apply q

theorem overlapCoordinatesSphere_first_ne_zero (coordinates : OverlapCoordinates) :
    sphereFirst (overlapCoordinatesSphere coordinates) ≠ 0 := by
  rw [overlapCoordinatesSphere_first]
  exact smul_ne_zero (overlapCoordinates_first_coeff_pos coordinates).ne'
    (norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num))

theorem overlapCoordinatesSphere_second_ne_zero (coordinates : OverlapCoordinates) :
    sphereSecond (overlapCoordinatesSphere coordinates) ≠ 0 := by
  rw [overlapCoordinatesSphere_second]
  exact smul_ne_zero coordinates.1.property.1.ne'
    (norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num))

theorem overlapCoordinatesSphere_first_phase (coordinates : OverlapCoordinates) :
    complexPhase (sphereFirst (overlapCoordinatesSphere coordinates))
      (overlapCoordinatesSphere_first_ne_zero coordinates) =
        overlapCoordinateFirstPhase coordinates := by
  have hphase : (overlapCoordinateFirstPhase coordinates : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  have hsmul : Real.sqrt (1 - (coordinates.1 : ℝ) ^ 2) •
      (overlapCoordinateFirstPhase coordinates : ℂ) ≠ 0 :=
    smul_ne_zero (overlapCoordinates_first_coeff_pos coordinates).ne' hphase
  simpa only [overlapCoordinatesSphere_first] using
    (complexPhase_pos_smul _ (overlapCoordinates_first_coeff_pos coordinates)
      (overlapCoordinateFirstPhase coordinates : ℂ) hphase hsmul |>.trans
        (complexPhase_circle_coe _ hphase))

theorem overlapCoordinatesSphere_second_phase (coordinates : OverlapCoordinates) :
    unmeridianPhase (sphereSecond (overlapCoordinatesSphere coordinates))
      (overlapCoordinatesSphere_second_ne_zero coordinates) =
        overlapCoordinateSecondPhase coordinates := by
  have hraw : ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  have hsmul : (coordinates.1 : ℝ) •
      ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ) ≠ 0 :=
    smul_ne_zero coordinates.1.property.1.ne' hraw
  simpa only [overlapCoordinatesSphere_second] using
    (unmeridianPhase_pos_smul _ coordinates.1.property.1
      ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ)
      hraw hsmul |>.trans
        (unmeridianPhase_meridian_coe _ hraw))

theorem overlapCoordinatesSphere_good (coordinates : OverlapCoordinates) :
    overlapCoordinatesSphere coordinates ∈ SphereGood := by
  refine sphereGood_iff (overlapCoordinatesSphere coordinates) |>.2
    ⟨overlapCoordinatesSphere_first_ne_zero coordinates,
      overlapCoordinatesSphere_second_ne_zero coordinates, ?_⟩
  rw [sphereSlope, overlapCoordinatesSphere_first_phase,
    overlapCoordinatesSphere_second_phase]
  change (coordinates.2.2.1 * coordinates.2.1 ^ 2) ^ 3 /
    (coordinates.2.2.1 * coordinates.2.1 ^ 3) ^ 2 ≠ 1
  rw [show (coordinates.2.2.1 * coordinates.2.1 ^ 2) ^ 3 /
      (coordinates.2.2.1 * coordinates.2.1 ^ 3) ^ 2 = coordinates.2.2.1 by
    have h := congrArg Prod.snd
      (slopeCoordinatesInv_right (coordinates.2.1, coordinates.2.2.1))
    exact h]
  exact coordinates.2.2.property

def overlapCoordinatesComplement (coordinates : OverlapCoordinates) : SphereTorusComplement :=
  ⟨overlapCoordinatesSphere coordinates,
    sphereGood_not_mem_range (overlapCoordinatesSphere_good coordinates)⟩

def overlapFromCoordinates (coordinates : OverlapCoordinates) : TrefoilOverlap :=
  ⟨overlapCoordinatesComplement coordinates,
    (trefoilCover_overlap_iff (overlapCoordinatesComplement coordinates)).2
      (overlapCoordinatesSphere_good coordinates)⟩

theorem overlapCoordinateFirstPhase_coordinates (p : TrefoilOverlap) :
    overlapCoordinateFirstPhase (overlapCoordinates p) = overlapFirstPhase p := by
  have h := congrArg Prod.fst
    (slopeCoordinatesInv_left (overlapFirstPhase p, overlapSecondPhase p))
  simpa [overlapCoordinateFirstPhase, overlapCoordinates, overlapTau, overlapDelta,
    overlapDeltaValue, slopeCoordinatesInv, slopeCoordinates] using h

theorem overlapCoordinateSecondPhase_coordinates (p : TrefoilOverlap) :
    overlapCoordinateSecondPhase (overlapCoordinates p) = overlapSecondPhase p := by
  have h := congrArg Prod.snd
    (slopeCoordinatesInv_left (overlapFirstPhase p, overlapSecondPhase p))
  simpa [overlapCoordinateSecondPhase, overlapCoordinates, overlapTau, overlapDelta,
    overlapDeltaValue, slopeCoordinatesInv, slopeCoordinates] using h

theorem overlapFromCoordinates_coordinates (p : TrefoilOverlap) :
    overlapFromCoordinates (overlapCoordinates p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change sphereFirst (overlapCoordinatesSphere (overlapCoordinates p)) = sphereFirst p.1.1
    rw [overlapCoordinatesSphere_first, overlapCoordinateFirstPhase_coordinates]
    change Real.sqrt (1 - ‖sphereSecond p.1.1‖ ^ 2) •
      (overlapFirstPhase p : ℂ) = sphereFirst p.1.1
    have hsphere := sphere_norm_sq p.1.1
    have hrad : 1 - ‖sphereSecond p.1.1‖ ^ 2 = ‖sphereFirst p.1.1‖ ^ 2 := by
      linarith
    rw [hrad, Real.sqrt_sq (norm_nonneg _)]
    exact norm_smul_complexPhase _ _
  · change sphereSecond (overlapCoordinatesSphere (overlapCoordinates p)) =
      sphereSecond p.1.1
    rw [overlapCoordinatesSphere_second, overlapCoordinateSecondPhase_coordinates]
    change ‖sphereSecond p.1.1‖ •
      ((meridianHomeomorph (overlapSecondPhase p) : Circle) : ℂ) =
        sphereSecond p.1.1
    have hmeridian : meridianHomeomorph (overlapSecondPhase p) =
        complexPhase (sphereSecond p.1.1) (overlap_second_ne_zero p) := by
      change meridianHomeomorph (meridianHomeomorph.symm
        (complexPhase (sphereSecond p.1.1) (overlap_second_ne_zero p))) = _
      exact meridianHomeomorph.apply_symm_apply _
    rw [hmeridian]
    exact norm_smul_complexPhase _ _

private theorem continuous_overlapFirstPhase : Continuous overlapFirstPhase := by
  apply Continuous.subtype_mk
  change Continuous (fun p : TrefoilOverlap =>
    ‖sphereFirst p.1.1‖⁻¹ • sphereFirst p.1.1)
  have hz : Continuous (fun p : TrefoilOverlap => sphereFirst p.1.1) :=
    continuous_sphereFirst.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  exact ((continuous_norm.comp hz).inv₀
    (fun p => norm_ne_zero_iff.mpr (overlap_first_ne_zero p))).smul hz

private theorem continuous_overlapSecondPhase : Continuous overlapSecondPhase := by
  apply meridianHomeomorph.symm.continuous.comp
  apply Continuous.subtype_mk
  change Continuous (fun p : TrefoilOverlap =>
    ‖sphereSecond p.1.1‖⁻¹ • sphereSecond p.1.1)
  have hw : Continuous (fun p : TrefoilOverlap => sphereSecond p.1.1) :=
    continuous_sphereSecond.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  exact ((continuous_norm.comp hw).inv₀
    (fun p => norm_ne_zero_iff.mpr (overlap_second_ne_zero p))).smul hw

private theorem continuous_overlapCoordinates : Continuous overlapCoordinates := by
  have hr : Continuous overlapRadius := by
    apply Continuous.subtype_mk
    exact continuous_norm.comp (continuous_sphereSecond.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have htau : Continuous overlapTau :=
    continuous_overlapSecondPhase.mul continuous_overlapFirstPhase.inv
  have hdeltaValue : Continuous overlapDeltaValue :=
    (continuous_overlapFirstPhase.pow 3).mul (continuous_overlapSecondPhase.pow 2).inv
  have hdelta : Continuous overlapDelta := by
    apply Continuous.subtype_mk
    exact hdeltaValue
  exact hr.prodMk (htau.prodMk hdelta)

private theorem continuous_overlapFromCoordinates : Continuous overlapFromCoordinates := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  let hr : OverlapCoordinates → ℝ := fun coordinates => (coordinates.1 : ℝ)
  let htau : OverlapCoordinates → Circle := fun coordinates => coordinates.2.1
  let hdelta : OverlapCoordinates → Circle := fun coordinates => coordinates.2.2.1
  have hcr : Continuous hr := continuous_subtype_val.comp continuous_fst
  have hctau : Continuous htau := continuous_fst.comp continuous_snd
  have hcdelta : Continuous hdelta :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hcu : Continuous (fun coordinates =>
      overlapCoordinateFirstPhase coordinates) :=
    hcdelta.mul (hctau.pow 2)
  have hcq : Continuous (fun coordinates =>
      overlapCoordinateSecondPhase coordinates) :=
    hcdelta.mul (hctau.pow 3)
  have hcuComplex : Continuous (fun coordinates =>
      (overlapCoordinateFirstPhase coordinates : ℂ)) :=
    continuous_subtype_val.comp hcu
  have hcqComplex : Continuous (fun coordinates =>
      ((meridianHomeomorph (overlapCoordinateSecondPhase coordinates) : Circle) : ℂ)) :=
    continuous_subtype_val.comp (meridianHomeomorph.continuous.comp hcq)
  exact continuous_c2
    ((Real.continuous_sqrt.comp (continuous_const.sub (hcr.pow 2))).smul hcuComplex)
    (hcr.smul hcqComplex)

def overlapCoordinatesMap : C(TrefoilOverlap, OverlapCoordinates) :=
  ⟨overlapCoordinates, continuous_overlapCoordinates⟩

def overlapFromCoordinatesMap : C(OverlapCoordinates, TrefoilOverlap) :=
  ⟨overlapFromCoordinates, continuous_overlapFromCoordinates⟩

theorem overlapFromCoordinates_first_phase (coordinates : OverlapCoordinates) :
    overlapFirstPhase (overlapFromCoordinates coordinates) =
      overlapCoordinateFirstPhase coordinates := by
  unfold overlapFirstPhase
  change complexPhase (sphereFirst (overlapCoordinatesSphere coordinates)) _ = _
  exact overlapCoordinatesSphere_first_phase coordinates

theorem overlapFromCoordinates_second_phase (coordinates : OverlapCoordinates) :
    overlapSecondPhase (overlapFromCoordinates coordinates) =
      overlapCoordinateSecondPhase coordinates := by
  unfold overlapSecondPhase
  change unmeridianPhase (sphereSecond (overlapCoordinatesSphere coordinates)) _ = _
  exact overlapCoordinatesSphere_second_phase coordinates

theorem overlapCoordinates_fromCoordinates (coordinates : OverlapCoordinates) :
    overlapCoordinates (overlapFromCoordinates coordinates) = coordinates := by
  apply Prod.ext
  · apply Subtype.ext
    change ‖sphereSecond (overlapCoordinatesSphere coordinates)‖ = (coordinates.1 : ℝ)
    rw [overlapCoordinatesSphere_second, norm_smul, Real.norm_eq_abs,
      abs_of_pos coordinates.1.property.1, Circle.norm_coe, mul_one]
  · apply Prod.ext
    · rw [overlapCoordinates, overlapTau, overlapFromCoordinates_first_phase,
        overlapFromCoordinates_second_phase]
      change (coordinates.2.2.1 * coordinates.2.1 ^ 3) /
        (coordinates.2.2.1 * coordinates.2.1 ^ 2) = coordinates.2.1
      have h := congrArg Prod.fst
        (slopeCoordinatesInv_right (coordinates.2.1, coordinates.2.2.1))
      simpa [slopeCoordinates, slopeCoordinatesInv] using h
    · apply Subtype.ext
      change overlapDeltaValue (overlapFromCoordinates coordinates) = coordinates.2.2.1
      rw [overlapDeltaValue, overlapFromCoordinates_first_phase,
        overlapFromCoordinates_second_phase]
      change (coordinates.2.2.1 * coordinates.2.1 ^ 2) ^ 3 /
        (coordinates.2.2.1 * coordinates.2.1 ^ 3) ^ 2 = coordinates.2.2.1
      have h := congrArg Prod.snd
        (slopeCoordinatesInv_right (coordinates.2.1, coordinates.2.2.1))
      simpa [slopeCoordinates, slopeCoordinatesInv] using h

def overlapCoordinatesHomeomorph : TrefoilOverlap ≃ₜ OverlapCoordinates where
  toFun := overlapCoordinates
  invFun := overlapFromCoordinates
  left_inv := overlapFromCoordinates_coordinates
  right_inv := overlapCoordinates_fromCoordinates
  continuous_toFun := continuous_overlapCoordinates
  continuous_invFun := continuous_overlapFromCoordinates

def overlapCoreRadius : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

def overlapCoreCoordinates (u : Circle) : OverlapCoordinates :=
  (overlapCoreRadius, u, realToPuncturedCircle 0)

def overlapContractRadius (s : Set.Icc (0 : ℝ) 1) (p : TrefoilOverlap) :
    Set.Ioo (0 : ℝ) 1 :=
  ⟨(1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * (overlapRadius p : ℝ), by
    constructor
    · by_cases hs : (s : ℝ) = 1
      · simpa [hs] using (overlapRadius p).property.1
      · have hone : 0 < 1 - (s : ℝ) := sub_pos.mpr (lt_of_le_of_ne s.property.2 hs)
        have hfirst : 0 < (1 - (s : ℝ)) * (1 / 2) := mul_pos hone (by norm_num)
        have hsecond : 0 ≤ (s : ℝ) * (overlapRadius p : ℝ) :=
          mul_nonneg s.property.1 (le_of_lt (overlapRadius p).property.1)
        linarith
    · by_cases hs : (s : ℝ) = 1
      · simpa [hs] using (overlapRadius p).property.2
      · have hone : 0 < 1 - (s : ℝ) := sub_pos.mpr (lt_of_le_of_ne s.property.2 hs)
        have hfirst : 0 < (1 - (s : ℝ)) * (1 / 2) := mul_pos hone (by norm_num)
        have hsecond : 0 ≤ (s : ℝ) * (1 - (overlapRadius p : ℝ)) :=
          mul_nonneg s.property.1 (sub_nonneg.mpr (le_of_lt (overlapRadius p).property.2))
        nlinarith⟩

def overlapContractCoordinates (s : Set.Icc (0 : ℝ) 1) (p : TrefoilOverlap) :
    OverlapCoordinates :=
  (overlapContractRadius s p, overlapTau p,
    realToPuncturedCircle ((s : ℝ) * puncturedCircleToReal (overlapDelta p)))

theorem overlapContractCoordinates_zero (p : TrefoilOverlap) :
    overlapContractCoordinates 0 p = overlapCoreCoordinates (overlapTau p) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [overlapContractCoordinates, overlapContractRadius, overlapCoreCoordinates,
      overlapCoreRadius]
  · apply Prod.ext
    · rfl
    · simp [overlapContractCoordinates, overlapCoreCoordinates]

theorem overlapContractCoordinates_one (p : TrefoilOverlap) :
    overlapContractCoordinates 1 p = overlapCoordinates p := by
  apply Prod.ext
  · apply Subtype.ext
    simp [overlapContractCoordinates, overlapContractRadius, overlapCoordinates]
  · apply Prod.ext
    · rfl
    · simpa [overlapContractCoordinates, overlapCoordinates] using
        (realToPuncturedCircle_left (overlapDelta p))

private theorem continuous_overlapContractCoordinates :
    Continuous (Function.uncurry overlapContractCoordinates) := by
  let hs : Set.Icc (0 : ℝ) 1 × TrefoilOverlap → ℝ := fun p => (p.1 : ℝ)
  let hr : Set.Icc (0 : ℝ) 1 × TrefoilOverlap → ℝ :=
    fun p => (overlapRadius p.2 : ℝ)
  let htau : Set.Icc (0 : ℝ) 1 × TrefoilOverlap → Circle :=
    fun p => overlapTau p.2
  let hdelta : Set.Icc (0 : ℝ) 1 × TrefoilOverlap → PuncturedCircle :=
    fun p => overlapDelta p.2
  have hcs : Continuous hs := continuous_subtype_val.comp continuous_fst
  have hcr : Continuous hr := continuous_subtype_val.comp
    (continuous_fst.comp (continuous_overlapCoordinates.comp continuous_snd))
  have hctau : Continuous htau :=
    (continuous_fst.comp continuous_snd).comp
      (continuous_overlapCoordinates.comp continuous_snd)
  have hcdelta : Continuous hdelta :=
    (continuous_snd.comp continuous_snd).comp
      (continuous_overlapCoordinates.comp continuous_snd)
  have hcontractRadius : Continuous (fun p : Set.Icc (0 : ℝ) 1 × TrefoilOverlap =>
      (1 - hs p) * (1 / 2) + hs p * hr p) :=
    ((continuous_const.sub hcs).mul continuous_const).add (hcs.mul hcr)
  have hcontractDelta : Continuous (fun p : Set.Icc (0 : ℝ) 1 × TrefoilOverlap =>
      realToPuncturedCircle (hs p * puncturedCircleToReal (hdelta p))) :=
    puncturedCircleHomeomorphReal.symm.continuous.comp
      (hcs.mul (puncturedCircleHomeomorphReal.continuous.comp hcdelta))
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact hcontractRadius
  · exact hctau.prodMk hcontractDelta

def overlapToCircleMap : C(TrefoilOverlap, Circle) :=
  ⟨overlapTau, (continuous_fst.comp continuous_snd).comp continuous_overlapCoordinates⟩

def overlapCoreCoordinatesMap : C(Circle, OverlapCoordinates) :=
  ⟨overlapCoreCoordinates, by
    exact continuous_const.prodMk (continuous_id.prodMk continuous_const)⟩

def overlapFromCircleMap : C(Circle, TrefoilOverlap) :=
  overlapFromCoordinatesMap.comp overlapCoreCoordinatesMap

theorem overlapToFrom (u : Circle) : overlapToCircleMap (overlapFromCircleMap u) = u := by
  change overlapTau (overlapFromCoordinates (overlapCoreCoordinates u)) = u
  have h := congrArg (fun coordinates : OverlapCoordinates => coordinates.2.1)
    (overlapCoordinates_fromCoordinates (overlapCoreCoordinates u))
  simpa [overlapCoordinates, overlapCoreCoordinates] using h

def overlapContract (s : Set.Icc (0 : ℝ) 1) (p : TrefoilOverlap) : TrefoilOverlap :=
  overlapFromCoordinates (overlapContractCoordinates s p)

private theorem continuous_overlapContract :
    Continuous (Function.uncurry overlapContract) :=
  continuous_overlapFromCoordinates.comp continuous_overlapContractCoordinates

theorem overlapContract_zero (p : TrefoilOverlap) :
    overlapContract 0 p = overlapFromCircleMap (overlapToCircleMap p) := by
  unfold overlapContract overlapFromCircleMap overlapFromCoordinatesMap
  rw [overlapContractCoordinates_zero]
  rfl

theorem overlapContract_one (p : TrefoilOverlap) : overlapContract 1 p = p := by
  rw [overlapContract, overlapContractCoordinates_one, overlapFromCoordinates_coordinates]

def overlapRadialHomotopy :
    (overlapFromCircleMap.comp overlapToCircleMap).Homotopy
      (ContinuousMap.id TrefoilOverlap) :=
  ContinuousMap.Homotopy.mk
    ⟨Function.uncurry overlapContract, continuous_overlapContract⟩
    overlapContract_zero overlapContract_one

def overlapSectionHomotopy :
    (overlapToCircleMap.comp overlapFromCircleMap).Homotopy
      (ContinuousMap.id Circle) :=
  ContinuousMap.Homotopy.mk
    ⟨fun p => p.2, continuous_snd⟩
    (fun u => (overlapToFrom u).symm) (fun _ => rfl)

def overlapCircleHomotopyEquiv : TrefoilOverlap ≃ₕ Circle where
  toFun := overlapToCircleMap
  invFun := overlapFromCircleMap
  left_inv := ⟨overlapRadialHomotopy⟩
  right_inv := ⟨overlapSectionHomotopy⟩

end

end Submission.TrefoilGeometry
