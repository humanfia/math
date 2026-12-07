import Submission.Clausen
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

namespace Submission.Helpers

open Complex
open scoped MatrixGroups Real UpperHalfPlane

noncomputable def chudnovskyTauComplex : ℂ :=
  (1 + Complex.I * Real.sqrt 163) / 2

lemma chudnovskyTauComplex_im : chudnovskyTauComplex.im = Real.sqrt 163 / 2 := by
  simp [chudnovskyTauComplex]

noncomputable def chudnovskyTau : ℍ :=
  UpperHalfPlane.mk chudnovskyTauComplex (by rw [chudnovskyTauComplex_im]; positivity)

lemma chudnovskyTau_re : (chudnovskyTau : ℂ).re = 1 / 2 := by
  simp [chudnovskyTau, chudnovskyTauComplex]

lemma chudnovskyTau_im : (chudnovskyTau : ℂ).im = Real.sqrt 163 / 2 := by
  simp [chudnovskyTau, chudnovskyTauComplex_im]

lemma chudnovskyTau_sq_sub :
    (chudnovskyTau : ℂ) ^ 2 - chudnovskyTau + 41 = 0 := by
  rw [show (chudnovskyTau : ℂ) = (1 + Complex.I * Real.sqrt 163) / 2 by
    simp [chudnovskyTau, chudnovskyTauComplex]]
  have hs : (Real.sqrt 163 : ℂ) ^ 2 = 163 := by
    norm_cast
    rw [Real.sq_sqrt]
    norm_num
  field_simp
  ring_nf
  rw [hs]
  norm_num

lemma rpow_three_halves_sq :
    ((640320 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (640320 : ℝ) ^ 3 := by
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 640320)]
  norm_num

theorem chudnovskySum_eq_pi_inv_of_modular_values
    (F M e2 e4 e6 : ℝ)
    (hF : chudnovskyF z0 = F)
    (hM : z0 * deriv chudnovskyF z0 = M)
    (hF_sq : F ^ 2 = e4)
    (hder : 6 * M + F = e2 * e4 / e6 * F)
    (hs2 : e2 - 6 / (π * Real.sqrt 163) =
      (724 * 640320 / 545140134 : ℝ) * e6 / e4)
    (hratio : e6 ^ 2 / e4 ^ 3 = ((640320 : ℝ) ^ 3 + 1728) / 640320 ^ 3)
    (hFpos : 0 < F) (he4pos : 0 < e4) (he6pos : 0 < e6) :
    chudnovskySum = π⁻¹ := by
  have hroot : 0 < Real.sqrt 163 := Real.sqrt_pos.2 (by norm_num)
  have hpi : 0 < π := Real.pi_pos
  have hCpow : 0 < (640320 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have he4ne : e4 ≠ 0 := ne_of_gt he4pos
  have he6ne : e6 ≠ 0 := ne_of_gt he6pos
  have hratio' :
      e4 ^ 3 / e6 ^ 2 = (640320 : ℝ) ^ 3 / ((640320 : ℝ) ^ 3 + 1728) := by
    field_simp [he4ne, he6ne] at hratio ⊢
    nlinarith
  have hscale_sq :
      (12 * 545140134 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
          (e4 / e6 * F)) ^ 2 = 163 := by
    calc
      _ = ((12 * 545140134 : ℝ) ^ 2 / (640320 : ℝ) ^ 3) *
          (e4 ^ 3 / e6 ^ 2) := by
        rw [show
          (12 * 545140134 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
              (e4 / e6 * F)) ^ 2 =
            (12 * 545140134 : ℝ) ^ 2 /
                ((640320 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 *
              (e4 ^ 2 / e6 ^ 2 * F ^ 2) by ring]
        rw [hF_sq, rpow_three_halves_sq]
        ring
      _ = 163 := by
        rw [hratio']
        field_simp
        nlinarith [chudnovskyConstants_quadratic]
  have hscale_pos :
      0 < 12 * 545140134 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
        (e4 / e6 * F) := by positivity
  have hscale :
      12 * 545140134 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
          (e4 / e6 * F) = Real.sqrt 163 := by
    nlinarith [hscale_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 163)]
  rw [chudnovskySum_eq_modularCore, hF, hM, hder]
  rw [show (724 * 640320 / 545140134 : ℝ) =
      e2 * e4 / e6 - 6 / (π * Real.sqrt 163) * e4 / e6 by
    field_simp [Real.pi_ne_zero, hroot.ne', he4ne, he6ne] at hs2 ⊢
    linarith]
  rw [← hscale]
  field_simp [Real.pi_ne_zero, hroot.ne', he4ne, he6ne]
  ring

end Submission.Helpers
