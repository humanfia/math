import Submission.Lib.CliffordSliceSchur
import Submission.Lib.CliffordScaleEnergy

/-! # Coefficient bounds for the angular divergence estimate -/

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

structure Bounds (z b a c R : ℝ) : Prop where
  hz : |z| ≤ 1
  hb : |b| ≤ 1.5
  ha : |a| ≤ 2.2
  hc : |c| ≤ 0.5
  hk : |z| *b^2 ≤ 0.99
  hr : 0 < R
  rel : k z b + e z*f z b c^2 = h b*(R^2-(z*a)^2)

namespace Bounds
variable (H : Bounds z b a c R)
include H

theorem ek : 0 ≤ e z ∧ e z ≤ 1 ∧ 0.0199 ≤ k z b ∧ k z b ≤ 1 ∧
    1 ≤ h b ∧ h b ≤ 3.25 := by
  have hz := sq_le_sq' (abs_le.mp H.hz).1 (abs_le.mp H.hz).2
  have hb := sq_le_sq' (abs_le.mp H.hb).1 (abs_le.mp H.hb).2
  have hk := pow_le_pow_left₀ (by positivity) H.hk 2
  rw [mul_pow,sq_abs] at hk
  delta e h k
  refine ⟨by linarith,sub_le_self _ (sq_nonneg _),by linarith,sub_le_self _ (by positivity),
    le_add_of_nonneg_right (sq_nonneg _),by linarith⟩

theorem r_bounds : 0.075 ≤ R ∧ R ≤ 3.5 ∧ |z*a| ≤ R := by
  obtain ⟨he,he',hk,hk',hh,hh'⟩ := H.ek
  have h₀ : 0 < k z b + e z * f z b c^2 := add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have hi := h₀.trans_eq H.rel
  have hj := pos_of_mul_pos_right hi (by linarith)
  have h₁ : |f z b c| ≤ 2.5 := by
    delta f
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add H.hb (mul_le_mul (mul_le_mul_of_nonneg_left H.hz (by norm_num))
      H.hc (abs_nonneg _) (by norm_num))).trans (by norm_num)
  have h₂ : |z*a| ≤ 2.2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) H.hz).trans H.ha
  have h₃ := sq_le_sq' (abs_le.mp h₂).1 (abs_le.mp h₂).2
  have h₄ := sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
  have h₅ : 0.0199 ≤ 3.25*R^2 := by
    linarith only [hk,H.rel,mul_nonneg he (sq_nonneg (f z b c)),mul_le_mul_of_nonneg_right hh' hj.le,
      sq_nonneg (z*a)]
  have h₆ : R^2 ≤ 2.2^2+1+2.5^2 := by
    linarith only [H.rel,h₃,hk',mul_le_mul_of_nonneg_right hh hj.le,
      mul_le_mul he' h₄ (sq_nonneg _) zero_le_one]
  exact ⟨by nlinarith [H.hr],by nlinarith,by nlinarith [H.hr,sq_abs (z*a)]⟩

theorem y_bound : |Y z b a c R| ≤ 7 := by
  have hR := H.hr
  obtain ⟨he,he',_,_,hh,_⟩ := H.ek
  have hb : |b+z*c| ≤ h b := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    delta h
    nlinarith only [mul_le_mul H.hz H.hc (abs_nonneg _) zero_le_one,sq_abs b,
      sq_nonneg (|b|-1/2)]
  have h₁ : |4*e z*c*(b+z*c)/h b| ≤ 2 := by
    rw [abs_div,abs_of_pos (show 0 < h b by linarith),div_le_iff₀ (by linarith : 0 < h b),
      abs_mul,abs_mul,abs_mul,abs_of_nonneg he,abs_of_pos (by norm_num : (0:ℝ)<4)]
    apply mul_le_mul _ hb (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul he' H.hc (abs_nonneg _) zero_le_one]
  have h₂ : |z*(a^2-b^2)| ≤ 5 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) H.hz).trans ?_
    rw [abs_le]
    constructor <;> nlinarith [abs_le.mp H.ha,abs_le.mp H.hb]
  delta Y
  rw [abs_div,abs_of_pos (by linarith : 0 < R+1),div_le_iff₀ (by linarith : 0 < R+1)]
  exact (abs_add_le _ _).trans (by linarith)

end Bounds
namespace Bounds
variable (H : Bounds z b a c R)
include H

theorem j_bound : |J z b a c R + e z*c/2| ≤ 17 + 3/R := by
  have hR := H.hr
  have he := H.ek.1
  have he' := H.ek.2.1
  have h₀ : |2*z*b^3/R| ≤ 3/R := by
    rw [abs_div,abs_of_pos hR]
    apply div_le_div_of_nonneg_right _ hR.le
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_pow]
    have hh := mul_le_mul H.hk H.hb (abs_nonneg _) (by norm_num)
    rw [show |b|^3 = b^2*|b| by rw [pow_succ,sq_abs]]
    linarith
  have h₁ : |z*a/R| ≤ 1 := by
    rw [abs_div,abs_of_pos hR,div_le_one hR]
    exact H.r_bounds.2.2
  have h₂ : |z*b| ≤ 1.5 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) H.hz).trans H.hb
  have h₃ : |z*a/R*(b*a)| ≤ 3.3 := by
    rw [abs_mul,abs_mul b]
    exact (mul_le_of_le_one_left (by positivity) h₁).trans
      ((mul_le_mul H.hb H.ha (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have h₄ : |b*Y z b a c R| ≤ 10.5 := by
    rw [abs_mul]
    exact (mul_le_mul H.hb H.y_bound (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h₅ : |e z*c| ≤ 0.5 := by
    rw [abs_mul,abs_of_nonneg he]
    exact (mul_le_of_le_one_left (abs_nonneg _) he').trans H.hc
  rw [show J z b a c R + e z*c/2 =
    z*b + 2*z*b^3/R + z*a/R*(b*a) + b*Y z b a c R - 1.5*(e z*c) by delta J; ring,abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄,abs_le.mp h₅]

theorem j_cost : R * (J z b a c R + e z*c/2)^2 / k z b ≤ 62400 := by
  have hR := H.hr
  have hk : 0 < k z b := lt_of_lt_of_le (by norm_num) H.ek.2.2.1
  rw [div_le_iff₀ hk]
  have hh := H.j_bound
  have hs := mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2) hR.le
  apply hs.trans
  rw [show R * (17+3/R)^2 = 289*R+102+9/R by field_simp;ring]
  have ht : 9/R ≤ 120 := (div_le_iff₀ hR).mpr (by linarith only [H.r_bounds.1])
  linarith only [ht,H.r_bounds.2.1,H.ek.2.2.1]

theorem ratio_control : R/k z b ≤ 1+7*|z|+900*z^2 := by
  obtain ⟨_,_,hk,hk',_,_⟩ := H.ek
  have h0 : 0 < k z b := by linarith
  have h₁ : R ≤ 1+7*|z| := by
    have h := le_abs_self (z*Y z b a c R)
    rw [abs_mul,zY H.hr H.rel] at h
    linarith only [h,mul_le_mul_of_nonneg_left H.y_bound (abs_nonneg z)]
  have h₂ : 1 - k z b ≤ 5.1*z^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) H.hb 4
    rw [show |b|^4 = b^4 by rw [show 4 = 2*2 by rfl,pow_mul,sq_abs,pow_mul]] at h
    delta k
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg z),sq_nonneg z]
  rw [div_le_iff₀ h0]
  linarith only [mul_le_mul_of_nonneg_left h₁ h0.le,
    mul_le_mul_of_nonneg_right H.r_bounds.2.1 (sub_nonneg.mpr hk'),h₂,
    mul_le_mul_of_nonneg_right hk (sq_nonneg z),sq_nonneg z]

end Bounds

end Submission.Lib.CliffordAxisHardy

