import Submission.Obl.Root.LogDetOrder
import Submission.Obl.Root.HessianTaylor

open Set
open scoped Matrix MatrixOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakMidpointDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℝ

/-- Midpoint concavity of log determinant on the positive definite cone. -/
theorem logdet_midpoint {P Q : Mat} (hP : P.PosDef) (hQ : Q.PosDef) :
    (Real.log P.det + Real.log Q.det) / 2 ≤
      Real.log ((1 / 2 : ℝ) • (P + Q)).det := by
  have hmid := (hP.add hQ).smul (show (0 : ℝ) < 1 / 2 by norm_num)
  have horder : P + Q ≤ (2 : ℝ) • ((1 / 2 : ℝ) • (P + Q)) := by
    simp only [smul_smul]
    norm_num
  have hh := LogDetOrder.logdet_sum_le hP hQ hmid horder
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strong convexity gives the precise midpoint deficit used by the weak
finite-difference comparison. -/
theorem strong_midpoint {V : E → ℝ} (hV : ContDiff ℝ 2 V) {b : ℝ}
    (hbound : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) (p q : E) :
    V ((1 / 2 : ℝ) • (p + q)) + b * ‖p - q‖ ^ 2 / 8 ≤ (V p + V q) / 2 := by
  have hh := HessianTaylor.central_lower hV hbound
    ((1 / 2 : ℝ) • (p + q)) ((1 / 2 : ℝ) • (p - q))
  have hp : (1 / 2 : ℝ) • (p + q) + (1 / 2 : ℝ) • (p - q) = p := by module
  have hq : (1 / 2 : ℝ) • (p + q) - (1 / 2 : ℝ) • (p - q) = q := by module
  rw [hp, hq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hh
  nlinarith

/-- The local density gain needs only the two pointwise weak Hessian equations;
no differentiability of the transport between these points is assumed. -/
theorem midpoint_density {P Q : Mat} (hP : P.PosDef) (hQ : Q.PosDef)
    {V : E → ℝ} (hV : ContDiff ℝ 2 V) {b uplus uminus : ℝ}
    (hbound : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (p q : E) (hp : Real.log P.det = V p - uplus)
    (hq : Real.log Q.det = V q - uminus) :
    Real.exp (-(uplus + uminus) / 2 + b * ‖p - q‖ ^ 2 / 8) ≤
      ((1 / 2 : ℝ) • (P + Q)).det * Real.exp (-V ((1 / 2 : ℝ) • (p + q))) := by
  have hm := (hP.add hQ).smul (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlog := logdet_midpoint hP hQ
  rw [hp, hq] at hlog
  have hconv := strong_midpoint hV hbound p q
  have he := Real.exp_le_exp.mpr (show
      -(uplus + uminus) / 2 + b * ‖p - q‖ ^ 2 / 8 ≤
        Real.log ((1 / 2 : ℝ) • (P + Q)).det - V ((1 / 2 : ℝ) • (p + q)) by linarith)
  simpa only [sub_eq_add_neg, Real.exp_add, Real.exp_log hm.det_pos] using he

/-- Quantitative amplification factor for a Gaussian source. -/
noncomputable def factor (b a H : ℝ) : ℝ :=
  Real.exp (-H ^ 2 / 2 + b * a ^ 2 / (2 * H ^ 2))

theorem factor_gt_one {b a H : ℝ} (hb : 0 < b) (hH : 0 < H)
    (ha : H ^ 2 / Real.sqrt b < a) : 1 < factor b a H := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ha0 : 0 < a := (div_nonneg (sq_nonneg H) hs.le).trans_lt ha
  have hh : H ^ 2 < a * Real.sqrt b := (div_lt_iff₀ hs).mp ha
  have hsq : H ^ 4 < b * a ^ 2 := by
    nlinarith [Real.sq_sqrt hb.le, sq_nonneg (H ^ 2 - a * Real.sqrt b),
      mul_pos (sub_pos.mpr hh) (add_pos (sq_pos_of_pos hH) (mul_pos ha0 hs))]
  apply Real.one_lt_exp_iff.mpr
  change 0 < -H ^ 2 / 2 + b * a ^ 2 / (2 * H ^ 2)
  have hd : 0 < 2 * H ^ 2 := by positivity
  have hg : H ^ 2 / 2 < b * a ^ 2 / (2 * H ^ 2) := by
    apply (lt_div_iff₀ hd).mpr
    nlinarith
  linarith

/-- On a strict second-difference superlevel set, the midpoint transport density
is uniformly greater than the Gaussian source density. -/
theorem midpoint_density_factor {P Q : Mat} (hP : P.PosDef) (hQ : Q.PosDef)
    {V : E → ℝ} (hV : ContDiff ℝ 2 V) {b a H δ uplus uminus u : ℝ}
    (hb : 0 < b) (hH : 0 < H) (ha : H ^ 2 / Real.sqrt b < a)
    (hbound : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (p q : E) (hp : Real.log P.det = V p - uplus)
    (hq : Real.log Q.det = V q - uminus)
    (hsource : (uplus + uminus) / 2 ≤ u + H ^ 2 / 2)
    (hδ : 2 * a < δ) (hinc : δ ≤ ‖p - q‖ * H) :
    factor b a H * Real.exp (-u) ≤
      ((1 / 2 : ℝ) • (P + Q)).det * Real.exp (-V ((1 / 2 : ℝ) • (p + q))) := by
  have ha0 : 0 < a := (div_nonneg (sq_nonneg H) (Real.sqrt_nonneg b)).trans_lt ha
  have hd : 0 < 2 * H ^ 2 := by positivity
  have hinc' : 2 * a ≤ ‖p - q‖ * H := hδ.le.trans hinc
  have hs : 4 * a ^ 2 ≤ ‖p - q‖ ^ 2 * H ^ 2 := by
    nlinarith [sq_nonneg (‖p - q‖ * H - 2 * a)]
  have hgain : b * a ^ 2 / (2 * H ^ 2) ≤ b * ‖p - q‖ ^ 2 / 8 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hs)]
  calc
    factor b a H * Real.exp (-u) =
        Real.exp (-H ^ 2 / 2 + b * a ^ 2 / (2 * H ^ 2) - u) := by
      rw [factor, ← Real.exp_add]
      congr 1
    _ ≤ Real.exp (-(uplus + uminus) / 2 + b * ‖p - q‖ ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := midpoint_density hP hQ hV hbound p q hp hq

end Submission.Obl.Root.WeakMidpointDensity
