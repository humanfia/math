import Submission.Obl.Clifford__gaussianFirstBarrier.Fit

/-! ## Control of the angular drift, including arbitrarily small q -/
open Submission.Lib.CliffordStripTrials (domain)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open scoped N
open Row (D₀)

theorem drift_core {r q P R D : ℝ} (hp : (r,q) ∈ domain) (hq : q ≠ 0)
    (hD : 0.0199 ≤ D) (hR : |P| ≤ R) :
    (q-r)/q^2*D+P*r/q ≤ 2*R+x r q*(2*(R*R/0.0199)) := by
  have hr := (abs_nonneg q).trans (show |q| ≤ r from hp.1)
  have hx := (halves hp).1
  have hR' := (abs_nonneg P).trans hR
  have hd : 0 ≤ D := by linarith
  have hq' := abs_pos.mpr hq
  have ht : P*r/q ≤ R*r/|q| := by
    apply (le_abs_self _).trans
    rw [abs_div,abs_mul,abs_of_nonneg hr]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR hr) hq'.le
  rcases le_total r (2*|q|) with h | h
  · have hc := sub_nonpos.mpr ((le_abs_self q).trans (show |q| ≤ r from hp.1))
    have he : R*r/|q| ≤ 2*R := (div_le_iff₀ hq').mpr
      ((mul_le_mul_of_nonneg_left h hR').trans_eq (by ring))
    exact (add_le_of_nonpos_of_le (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hc (sq_nonneg q)) hd) (ht.trans he)).trans
        (le_add_of_nonneg_right (by positivity))
  have h₁ : q-r ≤ -r/2 := by linarith [le_abs_self q]
  have h₂ : (q-r)/q^2*D ≤ (-r/2)/|q|^2*0.0199 := by
    rw [sq_abs]
    have hb : -r/2/q^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg q)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₁ (sq_nonneg q)) hd).trans
      (mul_le_mul_of_nonpos_left hD hb)
  have h₃ : -r/2/|q|^2*0.0199+R*r/|q| ≤ r*(R*R/(2*0.0199)) := by
    field_simp
    linarith only [mul_nonneg hr (sq_nonneg (R*|q|-0.0199))]
  have h₄ : r ≤ 4*x r q := by unfold x; linarith [neg_le_abs q]
  apply ((add_le_add h₂ ht).trans h₃).trans
  apply le_trans (mul_le_mul_of_nonneg_right h₄ (by positivity))
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  exact le_of_eq (by ring)

theorem drift_le {r q P R D c t : ℝ} (hp : (r,q) ∈ domain) (hq : q ≠ 0)
    (hD : 0.0199 ≤ D) (hR : |P| ≤ R) (hc : 0 ≤ c ∧ c ≤ 1.25) (ht : 0 ≤ t/q) :
    8*((q-r)/q^2*D*c+P*r/q*c-r/q*D*t) ≤ 20*R+x r q*(20*(R*R/0.0199)) := by
  have hr := (abs_nonneg q).trans (show |q| ≤ r from hp.1)
  have hx := (halves hp).1
  have hR' := (abs_nonneg P).trans hR
  have hd : 0 ≤ D := by linarith
  have hh : 0 ≤ r/q*D*t := by rw [show r/q*D*t = r*D*(t/q) by ring]; positivity
  have hu := mul_le_mul (drift_core hp hq hD hR) hc.2 hc.1 (by positivity)
  linarith only [hu,hh]

namespace Fit
variable {z : Row} {a : Data} (h : Fit z a)
include h

theorem drift :
    a.driftCost ≤ (20*z.R).real + Cartesian.x a.r a.q*(20*(z.R*z.R/D₀)).real := by
  have hd : 0.0199 ≤ a.result.D.finish := by rw [a.d_finish h.angle]; exact h.gap
  have hb := z.R.includes
  have h₂ := (hb.mul hb).div D₀_eq.le (by rw [D₀_eq]; norm_num)
  apply (drift_le h.dom h.angle hd h.R.bound h.ord h.points).trans
  exact add_le_add ((N.numeral 20).mul hb).upper
    (mul_le_mul_of_nonneg_left ((N.numeral 20).mul h₂).upper (halves h.dom).1)

end Fit
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
