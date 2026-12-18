import Submission.Lib.CliffordSlice

/-! # Additivity and vanishing across radial cuts -/

open MeasureTheory Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSlicePositive

variable {A F : Function2} {a b c : ℝ}

def segment (A F : Function2) (a b : ℝ) : ℝ :=
  ∫ r in Ioo a b, ∫ z in Ioo (-1:ℝ) 1, pair A F F (r,z)

theorem energy_segment (hA : Triangle.Data A) (hF : ContDiff ℝ ∞ F) :
    energy A F = segment A F 0 1 := by
  rw [energy_eq hA hF]
  exact setIntegral_prod (μ := volume) (ν := volume) (pair A F F)
    (s := Ioo 0 1) (t := Ioo (-1) 1) (pair_int hA hF hF)

theorem segment_add (hA : Triangle.Data A) (hF : ContDiff ℝ ∞ F)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    segment A F a b + segment A F b c = segment A F a c := by
  let J := fun r => ∫ z in Ioo (-1:ℝ) 1, pair A F F (r,z)
  have hi : Integrable (pair A F F)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo (-1:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact pair_int hA hF hF
  have hj : IntegrableOn J (Ioo (0:ℝ) 1) := hi.integral_prod_left
  have hab' : IntervalIntegrable J volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hj.mono_set (Ioo_subset_Ioo ha (hbc.trans hc)))
  have hbc' : IntervalIntegrable J volume b c :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).mpr
      (hj.mono_set (Ioo_subset_Ioo (ha.trans hab) hc))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hab' hbc'
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_of_le (hab.trans hbc), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hadd
  exact hadd

/-- Passing to the closure in the radial variable recovers the value on the cut. -/
theorem join_zero (hF : Continuous F) (hab : a < b)
    (h₁ : ∀ r ∈ Ioo a b, ∀ z ∈ Ioo (-1:ℝ) 1, F (r,z) = 0)
    (h₂ : ∀ r ∈ Ioo b c, ∀ z ∈ Ioo (-1:ℝ) 1, F (r,z) = 0) :
    ∀ r ∈ Ioo a c, ∀ z ∈ Ioo (-1:ℝ) 1, F (r,z) = 0 := by
  intro r hr z hz
  rcases le_or_gt r b with h|h
  · have he : EqOn (fun t => F (t,z)) (fun _ => (0:ℝ)) (Ioo a b) :=
      fun t ht => h₁ t ht z hz
    have hc := he.closure (hF.comp (continuous_id.prodMk continuous_const)) continuous_const
    rw [closure_Ioo hab.ne] at hc
    exact hc ⟨hr.1.le,h⟩
  · exact h₂ r ⟨h,hr.2⟩ z hz

end Submission.Lib.CliffordSlicePositive
