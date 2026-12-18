import Submission.Lib.CliffordGaussianLower.Taylor.Margin

/-! # A quantitative angular estimate

The reserve is subtracted inside the integral. The coefficient of n,
the logarithmic radial variation, need not have either sign. -/

open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordSlice
open Submission.Lib.CliffordSliceSchur (ratio dual)
open Submission.Lib.CliffordSliceDual (boundary e)
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordGaussianLower.Taylor (reserve Strong form_lower rangeError)
open Submission.Lib.CliffordGaussianLower.Road
open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordGaussianLower.Margin

variable {A : Function2} {F : Frame} {c : Cell} {r : ℝ} {v n : ℝ → ℝ}

theorem local_gap (ha : Triangle.Data A) (hw : Window A) (hs : Strong F c)
    (hr : r ∈ Ico c.a c.b) (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) (v n : ℝ → ℝ) (t : ℝ) :
    Barrier.slope (F.field (axis c r)) r z (v z) (n z) (deriv v z) (Barrier.running r v z) t ≤
      Barrier.density A r v n z - 2*t*Barrier.advance r v n z - reserve*(z*v z)^2 := by
  let b := Triangle.shape A (r,z)
  let a := 2*r*(1-r)*dr (Triangle.shape A) (r,z)
  let y := dt (Triangle.shape A) (r,z)
  let X := axis c r
  let w := Barrier.running r v z
  have hz' : |z| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2.le
  obtain ⟨hb,hu,hy⟩ := hw r z hr0 hr1.le hz'
  rw [mul_sub] at hu
  have he : 0 ≤ rangeError := by norm_num [rangeError]
  obtain ⟨U,V,hh⟩ := hs r hr hr0 hr1 z hz b a y hb hu hy a 0
    (by simpa using he) (by simpa using he)
  have hs' := form_lower hh (v z) (w-U*v z-V*t) t
  rw [Frame.eval_reduced _ _ _ _ _ _ _ _ _ _ _ (n z) (deriv v z)] at hs'
  simp only [mul_zero,zero_mul,add_zero] at hs'
  have hg := Submission.Lib.CliffordSliceSchur.window ha hw hr0 hr1.le hz'
    (v z) (n z) (deriv v z) (Barrier.h r z*t) ((F.arg X z).eval (v z) w t)
  change boundary z _ _ + z^2*(dual z b a y (ratio z b a y) _ _ _ + _ + _) ≤
    Barrier.density A r v n z at hg
  have hsl : Barrier.slope (F.field X) r z (v z) (n z) (deriv v z) w t =
      boundary z (v z) (deriv v z) + z^2*Barrier.cost (F.field X) r z (v z) (n z) (deriv v z) w t -
        2*t*Barrier.advance r v n z := rfl
  rw [hsl]
  change reserve * (v z)^2 ≤ dual z b a y (ratio z b a y) (v z) (Barrier.h r z*t)
    ((F.arg X z).eval (v z) w t) + _ + _ - Barrier.cost (F.field X) r z _ _ _ w t at hs'
  linarith only [hg,mul_le_mul_of_nonneg_left hs' (sq_nonneg z)]

def angularMass (v : ℝ → ℝ) := ∫ z in Ioo (0:ℝ) 1, (z*v z)^2

theorem flux_bound (ha : Triangle.Data A) (hw : Window A) (hs : Strong F c)
    (hr : r ∈ Ico c.a c.b) (hr0 : 0 < r) (hr1 : r < 1)
    (hv : ContDiff ℝ ∞ v) (hn : Continuous n) (t : ℝ) :
    Barrier.flux (F.field (axis c r)) r t v 1 ≤
    slice A r v n - 2*t*transport r v n - reserve * angularMass v := by
  have hd := Barrier.density_cont ha (show r ∈ Icc (0:ℝ) 1 from ⟨hr0.le,hr1.le⟩) hv hn
  have hc := Barrier.advance_cont r hv.continuous hn
  have h2 : Continuous (fun z => 2*t*Barrier.advance r v n z) := continuous_const.mul hc
  have h3 : Continuous (fun z => reserve*(z*v z)^2) :=
    continuous_const.mul ((continuous_id.mul hv.continuous).pow 2)
  have hF := F.good (axis c r)
  have h := Slice.compare zero_le_one ((hd.sub h2.continuousOn).sub h3.continuousOn)
    (Barrier.flux_cont hF r t hv.continuous)
    (fun z hz => ⟨_,Barrier.flux_deriv hF r t (n z) (hv.differentiable (by simp)) hz,
      local_gap ha hw hs hr hr0 hr1 hz v n t⟩)
  have hc' := hd.intervalIntegrable_of_Icc zero_le_one (μ := volume)
  have hi := h.1
  simp only [Pi.sub_apply] at hi
  rw [Barrier.flux_zero,sub_zero,
    intervalIntegral.integral_sub (hc'.sub (h2.intervalIntegrable 0 1)) (h3.intervalIntegrable 0 1),
    intervalIntegral.integral_sub hc' (h2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at hi
  simp only [integral_Ioc_eq_integral_Ioo] at hi
  exact hi

theorem angular (ha : Triangle.Data A) (hw : Window A) (hs : Strong F c)
    (hf : F.check c) (hr : r ∈ Ico c.a c.b) (hr0 : 0 < r) (hr1 : r < 1)
    {g d : ℝ} (he : 2*r*(1-r)*d + (4-r/(1-r))*g ≤
      c.read c.W r + 2*c.read c.G r*g - c.read c.J r*g^2)
    (hv : ContDiff ℝ ∞ v) (hn : Continuous n) :
    lower r g d v n ≤ slice A r v n - reserve * angularMass v := by
  have h := flux_bound ha hw hs hr hr0 hr1 hv hn (g*moment r v)
  rw [Barrier.flux_one (F.good _)] at h
  have hq := F.bound hf hr (moment r v) (g*moment r v)
  dsimp only at hq
  delta lower
  linarith only [h,hq,mul_le_mul_of_nonneg_right he (sq_nonneg (moment r v))]

end Submission.Lib.CliffordGaussianLower.Margin
