import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6coaxal.angle`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6coaxal__angle`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6coaxal__angle/`
belong to this obligation.
-/

noncomputable section

namespace Submission.Obl.p6coaxal__angle

open scoped ComplexConjugate

/-- `ω = exp(2πi/3)`, the primitive cube root of unity of the model. -/
def W : ℂ := Complex.exp ((2 * Real.pi / 3) * Complex.I)

lemma W_exp_form : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
    (-1/2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1/2 := by
    have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [Complex.exp_ofReal_mul_I, hcos, hsin]
  push_cast
  ring

lemma W_eq : W = (-1/2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have harg : ((2 * Real.pi / 3 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) / 3 := by push_cast; ring
  unfold W
  rw [← harg]
  exact W_exp_form

lemma W_re : W.re = -1/2 := by rw [W_eq]; simp

lemma W_im : W.im = Real.sqrt 3 / 2 := by rw [W_eq]; simp

lemma W_sq_eq : W ^ 2 = (-1/2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [W_eq, pow_two]
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im] <;>
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

lemma W_sq_re : (W ^ 2).re = -1/2 := by rw [W_sq_eq]; simp

lemma W_sq_im : (W ^ 2).im = -(Real.sqrt 3 / 2) := by rw [W_sq_eq]; simp

lemma W_ne_zero : W ≠ 0 := by
  intro h
  have him : W.im = 0 := by rw [h]; simp
  rw [W_im] at him
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma W_ne_one : W ≠ 1 := by
  intro h
  have him : W.im = 0 := by rw [h]; simp
  rw [W_im] at him
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma W_sq_add_W_add_one : W ^ 2 + W + 1 = 0 := by
  rw [W_sq_eq, W_eq]
  ring

lemma W_pow_three : W ^ 3 = 1 := by
  linear_combination (W - 1) * W_sq_add_W_add_one

lemma W_pow_four : W ^ 4 = W := by
  calc W ^ 4 = W ^ 3 * W := by ring
    _ = W := by rw [W_pow_three, one_mul]

lemma W_sub_ne_zero (x : ℝ) : (W : ℂ) - x ≠ 0 := by
  intro h
  have him : W.im = 0 := by
    have h' : W = (x : ℂ) := sub_eq_zero.mp h
    rw [h']
    simp
  rw [W_im] at him
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- For `x ∈ (-1/2, 1)` the exponential of `i` times the angle `∠(w, x, w²)` is the
ratio `(w² - x)/(w - x)`. -/
lemma exp_angle_mul_I (x : ℝ) (hx1 : -1/2 < x) (hx2 : x < 1) :
    Complex.exp ((InnerProductGeometry.angle (W - x) (W ^ 2 - x)) * Complex.I) =
      (W ^ 2 - x) / (W - x) := by
  have h3pos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu : (W : ℂ) - x ≠ 0 := W_sub_ne_zero x
  have hv : (W : ℂ) ^ 2 - x ≠ 0 := by
    intro h
    have him : (W ^ 2).im = 0 := by
      have h' : W ^ 2 = (x : ℂ) := sub_eq_zero.mp h
      rw [h']
      simp
    rw [W_sq_im] at him
    linarith
  have hu_re : ((W : ℂ) - x).re = -1/2 - x := by simp [Complex.sub_re, W_re]
  have hu_im : ((W : ℂ) - x).im = Real.sqrt 3 / 2 := by simp [Complex.sub_im, W_im]
  have hv_re : ((W : ℂ) ^ 2 - x).re = -1/2 - x := by
    rw [Complex.sub_re, W_sq_eq]
    simp
  have hv_im : ((W : ℂ) ^ 2 - x).im = -(Real.sqrt 3 / 2) := by
    rw [Complex.sub_im, W_sq_im]
    simp
  have hangle : InnerProductGeometry.angle (W - x) (W ^ 2 - x) =
      |((W ^ 2 - x) / (W - x)).arg| := by
    rw [InnerProductGeometry.angle_comm]
    exact Complex.angle_eq_abs_arg hv hu
  have hconj : (W : ℂ) ^ 2 - x = conj ((W : ℂ) - x) := by
    apply Complex.ext
    · rw [hv_re, Complex.conj_re, hu_re]
    · rw [hv_im, Complex.conj_im, hu_im]
  have hnorm : ‖((W : ℂ) ^ 2 - x)‖ = ‖((W : ℂ) - x)‖ := by
    rw [hconj, Complex.norm_conj]
  have hz_norm : ‖((W : ℂ) ^ 2 - x) / ((W : ℂ) - x)‖ = 1 := by
    rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hu)]
  have hz_im : 0 < (((W : ℂ) ^ 2 - x) / ((W : ℂ) - x)).im := by
    rw [Complex.div_im]
    simp only [Complex.normSq_apply, hu_re, hu_im, hv_re, hv_im]
    have hA : (0:ℝ) < (-1/2 - x) * (-1/2 - x) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    rw [← sub_div]
    rw [div_pos_iff]
    left
    constructor
    · have heq : -(Real.sqrt 3 / 2) * (-1/2 - x) - (-1/2 - x) * (Real.sqrt 3 / 2)
          = Real.sqrt 3 * (x + 1/2) := by ring
      rw [heq]
      have hx12 : (0:ℝ) < x + 1/2 := by linarith
      positivity
    · exact hA
  have harg_nonneg : 0 ≤ (((W : ℂ) ^ 2 - x) / ((W : ℂ) - x)).arg := by
    rw [Complex.arg_nonneg_iff]
    exact hz_im.le
  have harg_ne : (((W : ℂ) ^ 2 - x) / ((W : ℂ) - x)).arg ≠ 0 := by
    intro h
    rw [Complex.arg_eq_zero_iff] at h
    linarith [h.2]
  have harg_pos : 0 < (((W : ℂ) ^ 2 - x) / ((W : ℂ) - x)).arg :=
    lt_of_le_of_ne harg_nonneg (Ne.symm harg_ne)
  rw [hangle, abs_of_pos harg_pos]
  have hexp : Complex.exp ((((W : ℂ) ^ 2 - x) / ((W : ℂ) - x)).arg * Complex.I) =
      ((W : ℂ) ^ 2 - x) / ((W : ℂ) - x) := by
    have h := Complex.norm_mul_exp_arg_mul_I (((W : ℂ) ^ 2 - x) / ((W : ℂ) - x))
    rw [hz_norm] at h
    simpa using h
  exact hexp

/-- The first of the three angles of the statement, in the coordinates of the model. -/
lemma angle_one (x : ℝ) :
    EuclideanGeometry.angle W (x : ℂ) (W ^ 2) =
      InnerProductGeometry.angle (W - x) (W ^ 2 - x) := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub]

/-- The second of the three angles of the statement, in the coordinates of the model. -/
lemma angle_two (x : ℝ) :
    EuclideanGeometry.angle (W ^ 2) ((x : ℂ) * W) 1 =
      InnerProductGeometry.angle (W - x) (W ^ 2 - x) := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub]
  have h1 : (W : ℂ) ^ 2 - x * W = W * (W - x) := by ring
  have h2 : (1 : ℂ) - x * W = W * (W ^ 2 - x) := by
    have hh : W * (W ^ 2 - x) = W ^ 3 - x * W := by ring
    rw [hh, W_pow_three]
  rw [h1, h2, Complex.angle_mul_left W_ne_zero]

/-- The third of the three angles of the statement, in the coordinates of the model. -/
lemma angle_three (x : ℝ) :
    EuclideanGeometry.angle 1 ((x : ℂ) * W ^ 2) W =
      InnerProductGeometry.angle (W - x) (W ^ 2 - x) := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub]
  have h1 : (1 : ℂ) - x * W ^ 2 = W ^ 2 * (W - x) := by
    have hh : W ^ 2 * (W - x) = W ^ 3 - x * W ^ 2 := by ring
    rw [hh, W_pow_three]
  have h2 : (W : ℂ) - x * W ^ 2 = W ^ 2 * (W ^ 2 - x) := by
    have hh : W ^ 2 * (W ^ 2 - x) = W ^ 4 - x * W ^ 2 := by ring
    rw [hh, W_pow_four]
  rw [h1, h2, Complex.angle_mul_left (pow_ne_zero 2 W_ne_zero)]

/-- `exp((8/3)πi) = ω`. -/
lemma W_exp_eight : Complex.exp ((8 / 3 * Real.pi : ℝ) * Complex.I) = W := by
  have harg8 : (((8 / 3 * Real.pi : ℝ)) : ℂ) * Complex.I =
      ((4 : ℕ) : ℂ) * ((((2 * Real.pi / 3 : ℝ)) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg8, Complex.exp_nat_mul]
  have hW2 : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = W := by
    rw [W_exp_form, W_eq]
  rw [hW2, W_pow_four]

/-- The final algebraic step: the product relation for `W` forces `pqr = p + q + r + 1`. -/
lemma algebra (p q r : ℝ)
    (h : ((W : ℂ) ^ 2 - p) * ((W : ℂ) ^ 2 - q) * ((W : ℂ) ^ 2 - r) =
      W * ((W - p) * (W - q) * (W - r))) :
    p * q * r = p + q + r + 1 := by
  have hkey : ((W : ℂ) ^ 2 - p) * ((W : ℂ) ^ 2 - q) * ((W : ℂ) ^ 2 - r) -
      W * ((W - p) * (W - q) * (W - r)) =
      (1 + ((p : ℂ) + q + r) - p * q * r) * (1 - W) := by
    linear_combination
      (W ^ 4 - W ^ 3 - (1 + ((p : ℂ) + q + r)) * W ^ 2 + 2 * (1 + ((p : ℂ) + q + r)) * W -
        (1 + ((p : ℂ) + q + r))) * W_sq_add_W_add_one
  rw [h, sub_self] at hkey
  have h1W : (1 : ℂ) - W ≠ 0 := by
    intro hc
    exact W_ne_one (by linear_combination -hc)
  have hzero : (1 + ((p : ℂ) + q + r) - p * q * r) = 0 := by
    rcases mul_eq_zero.mp hkey.symm with h' | h'
    · exact h'
    · exact absurd h' h1W
  have hreal : (1 + (p + q + r) - p * q * r : ℝ) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa using hzero
  linarith

end Submission.Obl.p6coaxal__angle

open Submission.Obl.p6coaxal__angle in
theorem Submission.p6coaxal.angle : ∀ p q r : ℝ, p ∈ Set.Ioo (-1/2 : ℝ) 1 → q ∈ Set.Ioo (-1/2 : ℝ) 1 → r ∈ Set.Ioo (-1/2 : ℝ) 1 → EuclideanGeometry.angle (Complex.exp ((2 * Real.pi / 3) * Complex.I)) (p : ℂ) ((Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) + EuclideanGeometry.angle ((Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) ((q : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I))) 1 + EuclideanGeometry.angle 1 ((r : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) (Complex.exp ((2 * Real.pi / 3) * Complex.I)) = 8 / 3 * Real.pi → p * q * r = p + q + r + 1 := by
  intro p q r hp hq hr hsum
  have e1 : EuclideanGeometry.angle (Complex.exp ((2 * Real.pi / 3) * Complex.I)) (p : ℂ)
      ((Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) =
      InnerProductGeometry.angle (W - p) (W ^ 2 - p) := angle_one p
  have e2 : EuclideanGeometry.angle ((Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2)
      ((q : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I))) 1 =
      InnerProductGeometry.angle (W - q) (W ^ 2 - q) := angle_two q
  have e3 : EuclideanGeometry.angle 1 ((r : ℂ) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2)
      (Complex.exp ((2 * Real.pi / 3) * Complex.I)) =
      InnerProductGeometry.angle (W - r) (W ^ 2 - r) := angle_three r
  rw [e1, e2, e3] at hsum
  set ap : ℝ := InnerProductGeometry.angle (W - p) (W ^ 2 - p) with hap
  set aq : ℝ := InnerProductGeometry.angle (W - q) (W ^ 2 - q) with haq
  set ar : ℝ := InnerProductGeometry.angle (W - r) (W ^ 2 - r) with har
  have hexp : Complex.exp (((ap : ℂ) + aq + ar) * Complex.I) = W := by
    have hh : Complex.exp (((ap : ℂ) + aq + ar) * Complex.I) =
        Complex.exp (((8 / 3 * Real.pi : ℝ)) * Complex.I) := by
      rw [show ((ap : ℂ) + aq + ar) = ((ap + aq + ar : ℝ) : ℂ) by push_cast; ring]
      rw [hsum]
    rw [hh, W_exp_eight]
  have hprod : ((W ^ 2 - p) / (W - p)) * ((W ^ 2 - q) / (W - q)) * ((W ^ 2 - r) / (W - r)) = W := by
    have hL : Complex.exp (((ap : ℂ) + aq + ar) * Complex.I) =
        ((W ^ 2 - p) / (W - p)) * ((W ^ 2 - q) / (W - q)) * ((W ^ 2 - r) / (W - r)) := by
      rw [show ((ap : ℂ) + aq + ar) * Complex.I =
        (ap : ℂ) * Complex.I + (aq : ℂ) * Complex.I + (ar : ℂ) * Complex.I by ring]
      rw [Complex.exp_add, Complex.exp_add, exp_angle_mul_I p hp.1 hp.2,
        exp_angle_mul_I q hq.1 hq.2, exp_angle_mul_I r hr.1 hr.2]
    rw [← hL, hexp]
  have hmul : ((W : ℂ) ^ 2 - p) * ((W : ℂ) ^ 2 - q) * ((W : ℂ) ^ 2 - r) =
      W * (W - p) * (W - q) * (W - r) := by
    have hp' : (W : ℂ) - p ≠ 0 := W_sub_ne_zero p
    have hq' : (W : ℂ) - q ≠ 0 := W_sub_ne_zero q
    have hr' : (W : ℂ) - r ≠ 0 := W_sub_ne_zero r
    field_simp at hprod
    exact hprod
  exact algebra p q r (by rw [hmul]; ring)
