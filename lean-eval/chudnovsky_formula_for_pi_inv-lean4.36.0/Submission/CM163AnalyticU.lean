import Submission.CM163P41Symmetry

set_option warningAsError false

noncomputable section

namespace CM163EliminationCertificate

open Complex
open CM163Certificate Degree41Analytic
open CM163EliminationSparseData CM163SparsePolynomial

theorem sparseEval_ofReal (x : ℝ) (p : SparseIntPolynomial) :
    sparseEval (R := ℂ) (x : ℂ) p =
      (sparseEval (R := ℝ) x p : ℂ) := by
  induction p with
  | nil => simp [sparseEval]
  | cons t p ih =>
      rcases t with ⟨n, c⟩
      simp only [sparseEval, ih]
      push_cast
      ring

theorem guilleraAnalytic_p41_oriented :
    p41Value guilleraUAnalytic guilleraVAnalytic = 0 := by
  rw [p41Value_comm]
  exact p41Value_guillera_analytic_swapped

theorem guilleraAnalytic_first_remainder_zero :
    bivariateEval guilleraUAnalytic guilleraVAnalytic
      firstRemainderData = 0 := by
  have hp :
      bivariateEval guilleraUAnalytic guilleraVAnalytic q41Data ^ 2 -
        guilleraUAnalytic * guilleraVAnalytic *
          bivariateEval guilleraUAnalytic guilleraVAnalytic r41Data ^ 2 = 0 := by
    rw [← p41Value_eq_sparseData]
    exact guilleraAnalytic_p41_oriented
  have hfirst := first_elimination_identity
    guilleraUAnalytic guilleraVAnalytic
  have hsmall := guilleraAnalytic_small_factor_eq_zero
  unfold guilleraSmallFactor at hsmall
  rw [hp, hsmall] at hfirst
  simpa using hfirst.symm

theorem guilleraAnalytic_discriminant_zero_complex :
    sparseEval guilleraUAnalytic secondDData = 0 := by
  have hsecond := second_elimination_identity
    guilleraUAnalytic guilleraVAnalytic
  have hsmall := guilleraAnalytic_small_factor_eq_zero
  unfold guilleraSmallFactor at hsmall
  rw [hsmall, guilleraAnalytic_first_remainder_zero] at hsecond
  simpa using hsecond.symm

theorem guilleraUAnalytic_eq_ofReal_re :
    guilleraUAnalytic = (guilleraUAnalytic.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using guilleraUAnalytic_im

theorem guilleraAnalytic_discriminant_zero_real :
    sparseEval guilleraUAnalytic.re secondDData = 0 := by
  apply Complex.ofReal_injective
  change (sparseEval (R := ℝ) guilleraUAnalytic.re secondDData : ℂ) = 0
  calc
    (sparseEval (R := ℝ) guilleraUAnalytic.re secondDData : ℂ) =
        sparseEval (R := ℂ) (guilleraUAnalytic.re : ℂ) secondDData :=
      (sparseEval_ofReal guilleraUAnalytic.re secondDData).symm
    _ = sparseEval (R := ℂ) guilleraUAnalytic secondDData := by
      rw [guilleraUAnalytic_eq_ofReal_re]
      simp
    _ = 0 := guilleraAnalytic_discriminant_zero_complex

theorem guilleraUAnalytic_real_cubic :
    guilleraRealCubic guilleraUAnalytic.re = 0 := by
  have hD := guilleraAnalytic_discriminant_zero_real
  rw [discriminant_factorization] at hD
  have hu : guilleraUAnalytic.re ≠ 0 := by
    exact ne_of_lt (guilleraUAnalytic_sharp_bounds.2.trans (by norm_num))
  have hcofactor : sparseEval guilleraUAnalytic.re cofactorData ≠ 0 :=
    cofactor_ne_zero_on_narrow_interval
      guilleraUAnalytic_sharp_bounds.1 guilleraUAnalytic_sharp_bounds.2
  have hcubic :
      guilleraUAnalytic.re ^ 3 - 4 * guilleraUAnalytic.re ^ 2 +
        28 * guilleraUAnalytic.re + 2 = 0 := by
    rcases mul_eq_zero.mp hD with hprefix | hco
    · rcases mul_eq_zero.mp hprefix with hpow | hcubic
      · exact (pow_ne_zero 116 hu hpow).elim
      · exact hcubic
    · exact (hcofactor hco).elim
  exact hcubic

theorem guilleraUAnalytic_re_eq_radical :
    guilleraUAnalytic.re = guilleraURadical :=
  guilleraURadical_eq_of_real_cubic guilleraUAnalytic_real_cubic

theorem guilleraUAnalytic_eq_radical :
    guilleraUAnalytic = (guilleraURadical : ℂ) := by
  rw [guilleraUAnalytic_eq_ofReal_re, guilleraUAnalytic_re_eq_radical]

end CM163EliminationCertificate
