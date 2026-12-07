import Submission.SieveMoebiusProfile
import Mathlib.Analysis.MellinInversion

namespace Submission.SieveMoebiusTimeProfile

open Complex MeasureTheory Set
open Submission.SieveMoebiusNewman
open Submission.SieveMoebiusProfile

noncomputable def coprimeMoebiusTimeProfile
    (modulus : ℕ) (u : ℝ) : ℂ :=
  coprimeMoebiusProfile modulus (Real.exp u)

theorem norm_coprimeMoebiusTimeProfile_le_one
    (modulus : ℕ) (u : ℝ) :
    ‖coprimeMoebiusTimeProfile modulus u‖ ≤ 1 :=
  norm_coprimeMoebiusProfile_le_one modulus (Real.exp u)

lemma coprimeMoebiusTimeProfile_of_nonpos
    (modulus : ℕ) {u : ℝ} (hu : u < 0) :
    coprimeMoebiusTimeProfile modulus u = 0 := by
  rw [coprimeMoebiusTimeProfile, coprimeMoebiusProfile]
  have hExp : ¬1 ≤ Real.exp u := not_le.mpr (Real.exp_lt_one_iff.mpr hu)
  rw [if_neg hExp]

lemma exp_jacobian_mul_mellinKernel
    (modulus : ℕ) (z : ℂ) (u : ℝ) :
    |Real.exp u| •
        (coprimeMoebiusProfile modulus (Real.exp u) *
          (Real.exp u : ℂ) ^ (-(1 + z))) =
      coprimeMoebiusTimeProfile modulus u * exp (-z * u) := by
  have hLog : log (exp (u : ℂ)) = u :=
    log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg)
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, ofReal_exp,
    cpow_def_of_ne_zero (exp_ne_zero (u : ℂ)), hLog,
    coprimeMoebiusTimeProfile]
  calc
    exp (u : ℂ) *
        (coprimeMoebiusProfile modulus (Real.exp u) *
          exp ((u : ℂ) * -(1 + z))) =
      coprimeMoebiusProfile modulus (Real.exp u) *
        (exp (u : ℂ) * exp ((u : ℂ) * -(1 + z))) := by ring
    _ = coprimeMoebiusProfile modulus (Real.exp u) * exp (-z * u) := by
      rw [← exp_add]
      congr 2
      ring

theorem mellinProfileIntegral_eq_laplaceTimeProfile
    (modulus : ℕ) (z : ℂ) :
    (∫ t in Ioi (1 : ℝ),
        coprimeMoebiusProfile modulus t * (t : ℂ) ^ (-(1 + z))) =
      ∫ u in Ioi (0 : ℝ),
        coprimeMoebiusTimeProfile modulus u * exp (-z * u) := by
  let integrand := fun t : ℝ =>
    coprimeMoebiusProfile modulus t * (t : ℂ) ^ (-(1 + z))
  calc
    (∫ t in Ioi (1 : ℝ), integrand t) =
        ∫ t in Real.exp '' Ioi (0 : ℝ), integrand t := by
      rw [Real.image_exp_Ioi, Real.exp_zero]
    _ = ∫ u in Ioi (0 : ℝ),
        |Real.exp u| • integrand (Real.exp u) := by
      apply MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      · exact measurableSet_Ioi
      · intro u hu
        exact (Real.hasDerivAt_exp u).hasDerivWithinAt
      · exact Real.exp_injective.injOn
    _ = ∫ u in Ioi (0 : ℝ),
        coprimeMoebiusTimeProfile modulus u * exp (-z * u) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact exp_jacobian_mul_mellinKernel modulus z u

theorem newmanCoprimeMoebius_eq_laplaceTimeProfile
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    newmanCoprimeMoebius modulus z =
      ((1 + z) / z) * ∫ u in Ioi (0 : ℝ),
        coprimeMoebiusTimeProfile modulus u * exp (-z * u) := by
  rw [newmanCoprimeMoebius_eq_mellinProfile modulus hz,
    mellinProfileIntegral_eq_laplaceTimeProfile]

lemma coprimeMoebiusTimeProfile_zero (modulus : ℕ) :
    coprimeMoebiusTimeProfile modulus 0 = 1 := by
  simp [coprimeMoebiusTimeProfile, coprimeMoebiusProfile_one]

end Submission.SieveMoebiusTimeProfile
