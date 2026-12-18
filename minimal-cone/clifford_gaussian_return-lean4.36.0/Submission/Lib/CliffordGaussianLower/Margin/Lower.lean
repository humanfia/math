import Submission.Lib.CliffordGaussianLower.Margin.Radial
import Submission.Lib.CliffordGaussianLower.Margin.Inner
import Submission.Lib.CliffordGaussianLower.Margin.Middle
import Submission.Lib.CliffordGaussianLower.Margin.Outer

/-! # Quantitative lower bound after two observations

The observations are fixed, independent of the amplitude in the
window. The normalization agrees with the Gaussian Hessian on the
whole strip, including both signs of the angular coordinate. -/

open MeasureTheory Set
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordSlice
open Submission.Lib.CliffordSlicePositive
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordGaussianLower.Taylor (reserve inner_strong middle_strong outer_strong)
open Submission.Lib.CliffordGaussianLower.Road
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGaussianLower.Margin

def mass (F : Function2) := ∫ p in strip, p.1^2*rho p.1*(p.2*F p)^2

variable {A F : Function2}

theorem mass_eq (hf : Continuous F) (he : ∀ r z : ℝ, F (r,-z) = F (r,z)) :
    mass F = ∫ r in (0:ℝ)..1, massSlice F r := by
  let f (p : ℝ × ℝ) := p.1^2*weight p.1*(p.2*F p)^2
  have hc : Continuous f :=
    ((continuous_fst.pow 2).mul (weight_cont.comp continuous_fst)).mul ((continuous_snd.mul hf).pow 2)
  have hi : IntegrableOn f strip :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set strip_subset
  have h : mass F = ∫ p in strip, f p := by
    apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
    intro p hp
    simp only [f,weight_eq hp.1.2]
  refine h.trans ((setIntegral_prod f hi).trans ?_)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have h' : Continuous (fun z => f (r,z)) := hc.comp (continuous_const.prodMk continuous_id)
  dsimp only
  rw [integral_even h'.continuousOn (fun z _ => by simp only [f,he r z,neg_mul,neg_sq])]
  rw [massSlice,angularMass,mul_assoc 2]
  apply congrArg (fun x : ℝ => 2*x)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z _
  change r^2*weight r*(z*F (r,z))^2 = r*weight r*(z*(√r*F (r,z)))^2
  rw [mul_pow z (√r*_ ),mul_pow (√r),Real.sq_sqrt hr.1.le]
  ring

theorem account (hA : Triangle.Data A) (hf : ContDiff ℝ ∞ F)
    (he : ∀ r z : ℝ, F (r,-z) = F (r,z)) :
    (∫ r in (0:ℝ)..1, excess A F r) = energy A F - mass F / 100 := by
  have h : (∫ r in (0:ℝ)..1, Jfun A F r) = energy A F := by
    rw [energy_segment hA hf]
    delta Submission.Lib.CliffordSlicePositive.segment
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    exact (Jfun_eq A F ⟨hr.1.le,hr.2.le⟩).symm
  have ht : Continuous (fun r => reserve*massSlice F r) :=
    continuous_const.mul (massSlice_cont hf.continuous)
  delta excess
  rw [intervalIntegral.integral_sub ((Jfun_cont hA hf).intervalIntegrable 0 1)
    (ht.intervalIntegrable 0 1),intervalIntegral.integral_const_mul,h,← mass_eq hf.continuous he]
  delta reserve
  ring

theorem lower_of_moments (hA : Triangle.Data A) (hw : Window A)
    (hf : ContDiff ℝ ∞ F) (he : ∀ r z : ℝ, F (r,-z) = F (r,z))
    (hi : Mfun F (79/200) = 0) (ho : Mfun F (39/50) = 0) :
    mass F / 100 ≤ energy A F := by
  have h₁ : 0 ≤ ∫ r in (0:ℝ)..79/200, excess A F r :=
    nonneg_piece inner_checked inner_strong inner_edges (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hA hw hf he (.inl rfl) (.inr hi)
  have h₂ : 0 ≤ ∫ r in (79:ℝ)/200..39/50, excess A F r :=
    nonneg_piece middle_checked middle_strong middle_edges (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hA hw hf he (.inr hi) (.inr ho)
  have h₃ : 0 ≤ ∫ r in (39:ℝ)/50..1, excess A F r :=
    nonneg_piece outer_checked outer_strong outer_edges (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hA hw hf he (.inr ho) (.inl rfl)
  have hs := add_nonneg (add_nonneg h₁ h₂) h₃
  have hc := excess_cont hA hf
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),account hA hf he] at hs
  exact sub_nonneg.mp hs

theorem constrained :
    ∃ obs : Function2 →ₗ[ℝ] (Fin 2 → ℝ), ∀ A, Triangle.Data A → Window A →
      ∀ F : Function2, ContDiff ℝ ∞ F → (∀ r z : ℝ, F (r,-z) = F (r,z)) → obs F = 0 →
      (∫ p in strip, p.1^2*rho p.1*(p.2*F p)^2)/100 ≤ energy A F := by
  obtain ⟨obs,hobs⟩ := observations (79/200) (39/50)
  refine ⟨obs,fun A hA hw F hf he ho => ?_⟩
  obtain ⟨hi,hu⟩ := hobs F hf.continuous ho
  exact lower_of_moments hA hw hf he ((moment_eq _ _).symm.trans hi) ((moment_eq _ _).symm.trans hu)

end Submission.Lib.CliffordGaussianLower.Margin
