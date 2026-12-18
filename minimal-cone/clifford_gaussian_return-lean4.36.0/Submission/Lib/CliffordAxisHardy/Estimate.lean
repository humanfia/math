import Submission.Lib.CliffordAxisHardy.Coefficient

/-! # Subtracting three quarters of the angular divergence

The dual variable W is chosen as −x/(4z). It leaves a strictly positive
zeroth order term at the axis, with a uniform loss proportional to z².
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordEnergy (Point Space base amp vel weight hess strip_measurable strip_subset)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordScaleEnergy
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordWindow (Window strip energy variation center coeff)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordAxisHardy

open Submission.Lib.CliffordSliceDual (h e k f boundary)
open Submission.Lib.CliffordSliceSchur (ratio ratio_spec Y J dual zY)
variable {z b a c R : ℝ}


def cost (z b a c R : ℝ) :=
  1/2*(1-3*z^2) + z^2*(4+R+(a^2-6*b^2)/R - 4*b^2*a^2/(R*h b)) +
  1/2*z*e z*Y z b a c R - R*(e z/16 + (z*J z b a c R + e z*f z b c/4)^2/k z b)

namespace Bounds
variable (H : Bounds z b a c R)
include H

theorem square_cost : R*(e z/16 + (z*J z b a c R + e z*f z b c/4)^2/k z b) ≤
    0.28*(1 + 7*|z| + 900*z^2) + 187200*z^2 := by
  obtain ⟨he,he',hk,hk',_,_⟩ := H.ek
  have hr := H.hr
  have hk₀ : 0 < k z b := by linarith
  have hb : |e z*b/4| ≤ 0.375 := by
    rw [abs_div,abs_mul,abs_of_nonneg he,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [mul_le_mul he' H.hb (abs_nonneg _) zero_le_one]
  let u := z*(J z b a c R + e z*c/2)
  let v := e z*b/4
  have h₁ : (z*J z b a c R + e z*f z b c/4)^2 ≤ 3*u^2 + 0.2175 := by
    rw [show z*J z b a c R + e z*f z b c/4 = u+v by dsimp only [u,v,f]; ring]
    have hv : v^2 ≤ 0.375^2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    linarith only [sq_nonneg (2*u-v),hv]
  have h₂ : R*e z/16 ≤ 0.0625*(R/k z b) := by
    rw [← mul_div_assoc,le_div_iff₀ hk₀]
    linarith only [mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hk₀.le he').trans hk') hr.le]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (div_pos hr hk₀).le
  dsimp only [u] at h₃
  linear_combination h₂ + h₃ + 0.28 * H.ratio_control + 3*z^2 * H.j_cost

theorem axis_lower : 0.2-190000*z^2 ≤ cost z b a c R := by
  obtain ⟨he,he',_,_,hh,_⟩ := H.ek
  have hr := H.hr
  have h₁ : -180 ≤ (a^2-6*b^2)/R := by
    rw [le_div_iff₀ hr]
    linarith only [sq_nonneg a,H.r_bounds.1,sq_le_sq' (abs_le.mp H.hb).1 (abs_le.mp H.hb).2]
  have h₂ : 4*b^2*a^2/(R*h b) ≤ 260 := by
    have hh' : 0 < h b := by linarith
    rw [div_le_iff₀ (mul_pos hr hh')]
    have ha := sq_le_sq' (abs_le.mp H.ha).1 (abs_le.mp H.ha).2
    have hb : b^2 ≤ h b := by delta h; linarith
    linarith only [mul_le_mul hb ha (sq_nonneg _) hh'.le,
      mul_le_mul_of_nonneg_right H.r_bounds.1 hh'.le,hh']
  have h₃ : -(7*|z|) ≤ z*e z*Y z b a c R := by
    apply neg_le_of_abs_le
    rw [abs_mul,abs_mul,abs_of_nonneg he]
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul he' H.y_bound (abs_nonneg _) zero_le_one) (abs_nonneg z)]
  have h₄ : 5.46*|z| ≤ 0.02 + 400*z^2 := by
    have h := sq_nonneg (20*|z|-0.1365)
    rw [sub_sq,mul_pow,sq_abs] at h
    linarith
  delta cost
  linarith only [H.square_cost,h₃,h₄,sq_nonneg z,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg z),mul_le_mul_of_nonneg_left h₂ (sq_nonneg z),
    mul_nonneg (sq_nonneg z) hr.le]

end Bounds

theorem hardy (hz : |z| ≤ 1) (hb : |b| ≤ 1.5) (ha : |a| ≤ 2.2) (hc : |c| ≤ 0.5)
    (hk : |z| * b^2 ≤ 0.99) (x n p : ℝ) :
    3/4*boundary z x p + (0.2-190000*z^2)*x^2 ≤
    hess (z,b,a,c) (0,x,n,p) (0,x,n,p) := by
  have he : 0 ≤ e z := by delta e; nlinarith [abs_le.mp hz]
  have hk₀ : 0 < k z b := by
    have h := pow_le_pow_left₀ (by positivity) hk 2
    rw [mul_pow,sq_abs] at h
    delta k
    linarith
  let R := ratio z b a c
  obtain ⟨hr,heq⟩ := ratio_spec he hk₀ a c
  have H : Bounds z b a c R := ⟨hz,hb,ha,hc,hk,hr,heq⟩
  have hu := Submission.Lib.CliffordSliceSchur.bound he hk₀ hr heq x n p
  by_cases h₀ : z = 0
  · apply le_trans _ (hu 0 0)
    simp only [boundary,h₀]
    linarith only [sq_nonneg x]
  have h₁ : 0 < h b := by delta h; positivity
  have h₂ : 0 < R := hr
  calc
    _ ≤ 3/4*boundary z x p + cost z b a c R*x^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right H.axis_lower (sq_nonneg x))
    _ = boundary z x p + z^2*(dual z b a c R x 0 (-x/(4*z)) +
        2*n*0+4*e z*p*(-x/(4*z))) := by
      delta cost boundary dual
      field_simp
      ring
    _ ≤ _ := hu 0 _

end Submission.Lib.CliffordAxisHardy

