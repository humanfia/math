import Submission.Lib.CliffordTipGradient.Rows
import Submission.Lib.CliffordSideJets

/-! # First derivative estimates from the comparison window -/

open Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordWindow (Window)
open Submission.Lib.CliffordWindowBounds (coord coord_mem)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordJetWindow
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTipGradient

open Submission.Lib.CliffordWindow (center)
open Submission.Lib.CliffordWindowBounds (range_P center_ang)
open Submission.Lib.CliffordSideJets (diag norm_diag)

variable {r z : ℝ} {A : Function2}

theorem radial_chain (ha : Amplitude A) (hr : 0 < r) (z : ℝ) :
    2*r*dr (shape A) (r,z) - shape A (r,z) =
      2*(r*√r)*fderiv ℝ A (r,r*z) (1,z) := by
  have hv : HasDerivAt (fun x : ℝ => (x,x*z)) (1,z) r := by
    simpa using (hasDerivAt_id' r).prodMk ((hasDerivAt_id' r).mul_const z)
  have hd := (derivR (shape_diff ha hr z)).unique
    (((hasDerivAt_id' r).sqrt hr.ne').fun_mul
      (((ha.1.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt r hv))
  rw [hd]
  change 2*r*(1/(2*√r) * A (r,r*z) + √r * _) - √r*A (r,r*z) = _
  have hs := Real.sqrt_pos.mpr hr
  field_simp
  linear_combination -A (r,r*z) * Real.sq_sqrt hr.le

theorem angular_chain (ha : Amplitude A) (hr : 0 < r) (z : ℝ) :
    dt (shape A) (r,z) = r*√r*dt A (r,r*z) := by
  have hd := (derivZ (shape_diff ha hr z)).unique
    (((derivZ (ha.1.differentiable (by simp) (r,r*z))).comp z
      ((hasDerivAt_id' z).const_mul r)).const_mul (√r))
  rw [hd]
  ring

theorem center_chain (hr : 0 < r) (z : ℝ) :
    2*r*(1-r)*dr center (r,z) - (1-r)*center (r,z) =
      2*(1-r)*(r*√(coord r)) *
        (8/(1+7*r)^2 * polyR reference (coord r) (z^2) -
         3.5/(1+7*r) * poly reference (coord r) (z^2)) := by
  rw [center_r hr,center_poly]
  generalize polyR reference (coord r) (z^2) = a
  generalize poly reference (coord r) (z^2) = b
  generalize √(coord r) = w
  delta coord
  field_simp
  ring

theorem root_bound (hr : 0 < r) : √(coord r) ≤ 2.83*√r := by
  have h : coord r ≤ 8*r :=
    div_le_self (by positivity) (by linarith)
  nlinarith only [h,Real.sq_sqrt hr.le, Real.sq_sqrt
    (show 0 ≤ coord r by delta coord; positivity),hr,Real.sqrt_nonneg r,Real.sqrt_nonneg (coord r)]

def R (r : ℝ) := 144/(1+7*r)^2 + 25/(1+7*r)

theorem radial_center_bound (hr : 0 < r) (hu : r ≤ 1) (hz : |z| ≤ 1) :
    |2*r*(1-r)*dr center (r,z) - (1-r)*center (r,z)| ≤
      2*(1-r)*(r*√r)*R r := by
  have hy := coord_mem ⟨hr.le,hu⟩
  have hP := range_P hy hz
  rw [P_formula] at hP
  have h : |poly reference (coord r) (z^2)| ≤ 2.5 :=
    abs_le.mpr ⟨by linarith [hP.1], by linarith [hP.2]⟩
  have hd := sub_nonneg.mpr hu
  rw [center_chain hr, abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(1-r)*(r*√(coord r)))]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 8/(1+7*r)^2),
    abs_of_pos (by positivity : 0 < 3.5/(1+7*r))]
  calc
    _ ≤ 2*(1-r)*(r*(2.83*√r))*(8/(1+7*r)^2*6.34 + 3.5/(1+7*r)*2.5) := by
      gcongr
      · exact root_bound hr
      · exact radial hy hz
    _ = 2*(1-r)*(r*√r)*(143.5376/(1+7*r)^2 + 24.7625/(1+7*r)) := by ring
    _ ≤ _ := by delta R; gcongr <;> norm_num

theorem radial_estimate (ha : Amplitude A) (hw : Window A)
    (hr : 0 < r) (hu : r ≤ 0.3) (hz : |z| ≤ 1) :
    |fderiv ℝ A (r,r*z) (1,z)| ≤ R r + (0.00005/(1-r)+0.000005)/(r*√r) := by
  have h := hw r z hr (by linarith) hz
  have h₁ := h.2.1
  have h₂ := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ 1-r by linarith)
  rw [← abs_of_nonneg (by linarith : 0 ≤ 1-r)] at h₂
  rw [← abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-r)] at h₂
  have h₃ := radial_center_bound hr (by linarith) hz
  have h₄ := congrArg ((1-r) * ·) (radial_chain ha hr z)
  have hp : 0 < 1-r := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1-r)*(r*√r) by positivity)
  rw [← abs_of_pos (by positivity : 0 < 2*(1-r)*(r*√r)),← abs_mul,
    abs_of_pos (by positivity : 0 < 2*(1-r)*(r*√r)),mul_add]
  rw [show 2*(1-r)*(r*√r)*((0.00005/(1-r)+0.000005)/(r*√r)) =
    0.0001 + (1-r)*0.00001 by field_simp; ring]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,h₄]

def B (r z : ℝ) :=
  min (1.302/r) (2.83*(0.000006/r + 31.04/(1+7*r))*|z|)

theorem angular_estimate (ha : Amplitude A) (hw : Window A)
    (hr : 0 < r) (hu : r ≤ 1) (hz : |z| ≤ 1) :
    |dt A (r,r*z)| ≤ B r z + 0.0001/(r*√r) := by
  have h := (hw r z hr hu hz).2.2
  have e : |dt center (r,z)| ≤ r*√r*B r z := by
    rw [B,mul_min_of_nonneg _ _ (by positivity : 0 ≤ r*√r)]
    apply le_min
    · refine (center_ang hr hu hz).trans ((mul_le_mul_of_nonneg_right
        (root_bound hr) (by norm_num : (0:ℝ) ≤ 46/100)).trans ?_)
      field_simp
      norm_num
    · rw [center_z hr,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul (root_bound hr) (angular (coord_mem ⟨hr.le,hu⟩) hz)
        (abs_nonneg _) (by positivity)).trans ?_
      delta coord
      exact le_of_eq (by field_simp; ring)
  apply le_of_mul_le_mul_left _ (show 0 < r*√r by positivity)
  rw [mul_add, mul_div_cancel₀ _ (by positivity : r*√r ≠ 0)]
  rw [← abs_of_pos (by positivity : 0 < r*√r), ← abs_mul, ← angular_chain ha hr]
  rw [abs_of_pos (by positivity : 0 < r*√r)]
  linarith only [e,h,abs_sub_abs_le_abs_sub (dt (shape A) (r,z)) (dt center (r,z))]

theorem gradient_estimate (ha : Amplitude A) (hw : Window A)
    (hr : 0 < r) (hu : r ≤ 0.3) (hz : |z| ≤ 1) :
    ‖fderiv ℝ A (r,r*z)‖ ≤ R r + (1+|z|)*B r z +
      (0.00005/(1-r)+0.000105+0.0001*|z|)/(r*√r) := by
  have h := radial_estimate ha hw hr hu hz
  have w := angular_estimate ha hw hr (by linarith) hz
  have hd (s : ℝ) (hs : |s| = 1) :
      ‖fderiv ℝ A (r,r*z) (diag s)‖ ≤
      |fderiv ℝ A (r,r*z) (1,z)| + (1+|z|)*|dt A (r,r*z)| := by
    have e : diag s = ((1,z) : ℝ × ℝ) + (s-z) • ((0,1) : ℝ × ℝ) := by
      ext <;> simp [diag]
    rw [Real.norm_eq_abs,e,map_add,map_smul,smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub s z).trans_eq (by rw [hs])) (abs_nonneg _)
  refine (norm_diag (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1) _).trans
    ((max_le (hd 1 (by simp)) (hd (-1) (by simp))).trans ?_)
  exact (add_le_add h (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1+|z|))).trans_eq
    (by ring)

end Submission.Lib.CliffordTipGradient
