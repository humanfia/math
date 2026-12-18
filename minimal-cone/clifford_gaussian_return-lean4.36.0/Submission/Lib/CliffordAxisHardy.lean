import Submission.Lib.CliffordAxisHardy.Point
import Submission.Lib.CliffordAxisHardy.Sample

/-! # Energy controls mass across the axis

The angular divergence has zero integral. Subtract only 3/4 of it from
the second variation, which gives a strictly positive value term even
where the standard mass density vanishes. Applicable at positive scale
using the integrability and divergence lemmas of stripDrivenEnergy.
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

open Submission.Lib.CliffordSliceDual (boundary)
open Submission.Lib.CliffordStripMass (Peak)
variable {k : ℕ} {U A : Function2}

def flux (k : ℕ) (F : Function2) (p : Point) :=
  density k p.1 * boundary p.2 (vel F p).2.1 (vel F p).2.2.2

def quadratic (k : ℕ) (A F : Function2) (p : Point) :=
  density k p.1 * hess (chart k A p) (tangent k F p) (tangent k F p)

/-- A bound with no z² in the integrand on the left. -/
theorem plain_estimate (hk : 3 ≤ k) (ha : Amplitude A) (hm : Margins (1/100) A)
    (hu : Amplitude U)
    (hd : ∀ p ∈ strip, |(chart k A p).2.2.1 - (base A p).2.2.1| ≤ 0.04)
    (hw : ∀ r ∈ Ioo (0:ℝ) 1, r * weight r ≤ 1.01 * density k r)
    (hi : IntegrableOn (quadratic k A (amp U)) strip)
    (hj : IntegrableOn (flux k (amp U)) strip)
    (hz : (∫ p in strip, flux k (amp U) p) = 0) :
    0.2*plain U ≤ 1.01*(E k A (amp U) + 190000*N k (amp U)) := by
  have hh := norm_integrable hk (amp_test hu).1.continuous
  have hp := plain_int hu.1.continuous
  have h := setIntegral_mono_on (hp.const_mul 0.2)
    (((Integrable.add hi (hh.const_mul 190000)).sub (hj.const_mul (3/4))).const_mul 1.01)
    strip_measurable (by
      intro p hps
      have h1 := mul_le_mul_of_nonneg_left (point ha hm hps (hd _ hps) (amp U))
        (density_pos hk hps.1).le
      have h2 := mul_le_mul_of_nonneg_right (hw _ hps.1)
        (mul_nonneg hps.1.1.le (sq_nonneg (amp U p)))
      simp only [Pi.sub_apply,Pi.add_apply,quadratic,flux]
      linear_combination 1.01 * h1 + 0.2 * h2)
  rw [integral_const_mul,integral_const_mul,
    integral_sub' (Integrable.add hi (hh.const_mul _)) (hj.const_mul _),
    integral_add' hi (hh.const_mul _),integral_const_mul,integral_const_mul,hz,mul_zero,sub_zero] at h
  exact h

theorem no_first_of_energy (hk : 3 ≤ k) (ha : Amplitude A) (hm : Margins (1/100) A)
    (hu : Amplitude U) (hs : Slow U)
    (hd : ∀ p ∈ strip, |(chart k A p).2.2.1 - (base A p).2.2.1| ≤ 0.04)
    (hw : ∀ r ∈ Ioo (0:ℝ) 1, r * weight r ≤ 1.01 * density k r)
    (hi : IntegrableOn (quadratic k A (amp U)) strip)
    (hj : IntegrableOn (flux k (amp U)) strip)
    (hz : (∫ p in strip, flux k (amp U) p) = 0)
    (he : E k A (amp U) ≤ 1/10^33) (hn : N k (amp U) ≤ 1/10^35)
    {r q : ℝ} (hr : r ∈ Icc 0.7502 0.9283) (hq : |q| + 0.0004 ≤ r) : ¬Peak U 1 (r,q) := by
  exact no_first hu hs (by
    linarith only [plain_estimate hk ha hm hu hd hw hi hj hz,he,hn]) hr hq

end Submission.Lib.CliffordAxisHardy

