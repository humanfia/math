import Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain.Boundary

namespace Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain

open scoped BigOperators
open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin (PIC)
open Submission.Obl.SphereFlow__PIC2__nonneg_sectional_trace_bounds (secMat)

lemma boundary_gain {n : ℕ} (hn : 4 ≤ n) {s : ℝ} (hs : 0 < s)
    {R : Tensor n} (hR : PIC R)
    (hp : ∀ w : Fin n → ℝ, paramP n s*scal R/(n : ℝ)*(∑ i, w i*w i) ≤ qform (ric R) w)
    (hne : R ≠ 0) {v : Fin n → ℝ} (hv : ∑ i, v i*v i = 1)
    (he : qform (ric R) v = paramP n s*scal R/(n : ℝ)) :
    0 < qform (ric (inverse (paramA n s) (paramB s)
      (Q (deformation (paramA n s) (paramB s) R)))) v -
      paramP n s*scal (inverse (paramA n s) (paramB s)
        (Q (deformation (paramA n s) (paramB s) R)))/(n : ℝ) := by
  let a := paramA n s
  let b := paramB s
  let p := paramP n s
  let r := scal R/(n : ℝ)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn0 := ne_of_gt hnpos
  have hu : 1+((n : ℝ)-2)*b ≠ 0 := (denomB_pos hn hs).ne'
  have hk : 1+2*((n : ℝ)-1)*a ≠ 0 := (denomA_pos hn hs).ne'
  have htr : scal R = (n : ℝ)*r := by dsimp [r]; field_simp
  have hr : 0 < r := div_pos (scalar_pos hn hR hne) hnpos
  have hp' : ∀ w : Fin n → ℝ, (p*r)*(∑ i, w i*w i) ≤ qform (ric R) w := by
    simpa only [p, r, mul_div_assoc] using hp
  have he' : qform (ric R) v = p*r := by
    simpa only [p, r, mul_div_assoc] using he
  have hev := active_eigenvector (ric_symmetric hR.1) hp' hv he'
  have hpar : p < 1 ∧ 0 < eta n a b p ∧ 0 ≤ (1-p)*(2*a-p-2*b*(1-p)) :=
    parameter_estimates hn hs
  have hneig : p*r ≠ r := ne_of_lt (by nlinarith [mul_pos (sub_pos.mpr hpar.1) hr])
  have hsq : (n : ℝ)*r^2 < ∑ i, ∑ j, (ric R i j)^2 :=
    strict_square_bound htr hv he' hneig
  have hpair := pairing_lower (ric_symmetric hR.1) (secMat_psd hn hR v) hp'
  rw [secMat_trace, he'] at hpair
  have h₁ : 0 ≤ pairing (secMat R v) (ric R)-(p*r)^2 := by nlinarith
  have h₂ : 0 < eta n a b p*((∑ i, ∑ j, (ric R i j)^2)-(n : ℝ)*r^2) :=
    mul_pos hpar.2.1 (sub_pos.mpr hsq)
  have h₃ : 0 ≤ (1-p)*(2*a-p-2*b*(1-p))*r^2 := mul_nonneg hpar.2.2 (sq_nonneg r)
  have hdef : deformation a b R = shift R b (2*(a-b)*r) := by
    ext i j k l
    simp only [deformation, shift, r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change 0 < qform (ric (inverse a b (Q (deformation a b R)))) v -
    p*scal (inverse a b (Q (deformation a b R)))/(n : ℝ)
  rw [hdef, boundary_identity hR.1 a b p r hn0 hu hk htr hv he' hev]
  linarith

end Submission.Obl.SphereFlow__PIC2__bw_ricci_boundary_gain
