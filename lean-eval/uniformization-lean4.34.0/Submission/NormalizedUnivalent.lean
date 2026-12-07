import Submission.ThirdParty.DeBranges.AreaTheorem
import Submission.ThirdParty.DeBranges.RootTransform
import Submission.ThirdParty.TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Bounds for normalized univalent functions

This file develops the coefficient and growth estimates needed to apply Montel's theorem to
normalized univalent maps of the unit disk.
-/

namespace Submission

open Complex Metric Set
open BenchmarkMathlib.LeanEval.deBranges_theorem.Submission

private lemma taylorCoeff_exteriorAnalyticFactor_two
    {L : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hL : DifferentiableOn ℂ L (ball 0 R)) (hL0 : L 0 = 0)
    (hL1 : deriv L 0 = 0) :
    taylorCoeff (exteriorAnalyticFactor L) 2 = -taylorCoeff L 2 := by
  have hzero : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hH : DifferentiableOn ℂ (exteriorAnalyticFactor L) (ball 0 R) :=
    exteriorAnalyticFactor_differentiableOn hL
  have hHd : DifferentiableAt ℂ (exteriorAnalyticFactor L) 0 :=
    hH.differentiableAt (isOpen_ball.mem_nhds hzero)
  have hLd : DifferentiableAt ℂ (deriv L) 0 :=
    (hL.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hzero)
  have hprod : deriv (fun z => -exteriorAnalyticFactor L z * deriv L z) 0 =
      -deriv (exteriorAnalyticFactor L) 0 * deriv L 0 +
        (-exteriorAnalyticFactor L 0) * deriv (deriv L) 0 := by
    change deriv ((-exteriorAnalyticFactor L) * deriv L) 0 = _
    exact (hHd.hasDerivAt.neg.mul hLd.hasDerivAt).deriv
  have heq := (deriv_exteriorAnalyticFactor_eq hL).deriv isOpen_ball hzero
  rw [hprod] at heq
  simp [taylorCoeff, iteratedDeriv_succ', hL0, hL1, heq]
  ring

private lemma normalized_second_coefficient_extended
    {f : ℂ → ℂ} {R : ℝ} (hR1 : 1 < R)
    (hf : NormalizedUnivalentOn f R) : ‖taylorCoeff f 2‖ ≤ 2 := by
  have hR : 0 < R := zero_lt_one.trans hR1
  obtain ⟨L, hL, hL0, hexp⟩ := exists_normalized_log_dslope hR hf
  let S : ℝ := (1 + Real.sqrt R) / 2
  have hsqrt0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have hsqrt_sq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
  have hsqrt1 : 1 < Real.sqrt R := by nlinarith
  have hS1 : 1 < S := by
    dsimp [S]
    linarith
  have hS : 0 < S := zero_lt_one.trans hS1
  have hSR : S ^ 2 < R := by
    dsimp [S]
    nlinarith
  let K : ℂ → ℂ := rootTransform L 2
  let LK : ℂ → ℂ := rootTransformLog L 2
  have hK : NormalizedUnivalentOn K S :=
    normalizedUnivalentOn_rootTransform hR (by norm_num) hf hL hL0 hexp hSR
  have hLK : DifferentiableOn ℂ LK (ball 0 S) :=
    rootTransformLog_differentiableOn (by norm_num) hL hSR
  have hLK0 : LK 0 = 0 := rootTransformLog_zero (by norm_num) hL0
  have hLKexp : ∀ z ∈ ball (0 : ℂ) S,
      Complex.exp (LK z) = dslope K 0 z := by
    intro z _hz
    simpa [LK, K] using
      (rootTransform_exp_log_eq_dslope hR (by norm_num) hL hL0 z)
  have hLK1 : deriv LK 0 = 0 := by
    have h := taylorCoeff_rootTransformLog_add_lt hS (by norm_num) hL hSR
      (k := 0) (r := 1) (by norm_num) (by norm_num)
    simpa [LK, taylorCoeff] using h
  have hfactor : taylorCoeff (exteriorAnalyticFactor LK) 2 =
      -taylorCoeff LK 2 :=
    taylorCoeff_exteriorAnalyticFactor_two hS hLK hLK0 hLK1
  have hLK2 : taylorCoeff LK 2 = taylorCoeff L 1 / 2 := by
    simpa [LK] using
      (taylorCoeff_rootTransformLog_mul hS (by norm_num) hL hSR 1)
  have hL1 : taylorCoeff L 1 = taylorCoeff f 2 := by
    have hrec := normalized_log_recurrence hR hf.1 hL hexp 0
    have hrec' : taylorCoeff f 2 = 2 * (taylorCoeff L 1 / 2) := by
      simpa [logarithmicCoeff, taylorCoeff_one hf.2.2.2] using hrec
    calc
      taylorCoeff L 1 = 2 * (taylorCoeff L 1 / 2) := by ring
      _ = taylorCoeff f 2 := hrec'.symm
  have harea := exteriorFactorAreaSum_le_one hS1 hK hLK hLK0 hLKexp 2
  simp [exteriorFactorAreaSum] at harea
  rw [hfactor, hLK2, hL1, norm_neg, norm_div] at harea
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hnorm2] at harea
  linarith

/-- The second Taylor coefficient of a normalized univalent map of the unit disk has norm at most
two. -/
theorem normalizedUnivalent_taylorCoeff_two_le
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (ball 0 1))
    (hfi : (ball (0 : ℂ) 1).InjOn f) (hf0 : f 0 = 0)
    (hf1 : deriv f 0 = 1) : ‖taylorCoeff f 2‖ ≤ 2 := by
  exact taylorCoeff_norm_le_of_extendedDisk hfd hfi hf0 hf1
    (fun _ _ hR hg => normalized_second_coefficient_extended hR hg)

end Submission
