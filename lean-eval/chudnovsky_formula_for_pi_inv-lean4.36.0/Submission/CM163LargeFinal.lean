import Submission.CM163LargePowers

set_option warningAsError false

noncomputable section

open Complex

namespace CM163Certificate

theorem guilleraAnalytic_large_factor_ne_zero :
    guilleraLargeFactor guilleraUAnalytic guilleraVAnalytic ≠ 0 := by
  intro hlarge
  have hre := congrArg Complex.re hlarge
  rw [guilleraLargeFactor_rewrite] at hre
  change ((largeW - 8) ^ 2 + 192 - 3 * largeZ ^ 3).re = 0 at hre
  norm_num [pow_two, Complex.mul_re] at hre
  have hwsq : (17 : ℝ) ^ 2 < (largeW.re - 8) ^ 2 :=
    sub_eight_sq_gt_289 largeW_re_upper
  have hwimsq : largeW.im ^ 2 < (36 : ℝ) :=
    sq_lt_36_of_abs_lt_six largeW_im_abs_upper
  have hzre : |(largeZ ^ 3).re| < (1 : ℝ) / 1000 :=
    cube_re_abs_lt_milli largeZ_norm_upper
  nlinarith only [hre, hwsq, hwimsq, (abs_lt.mp hzre).1,
    (abs_lt.mp hzre).2]

theorem guilleraAnalytic_small_factor_eq_zero :
    guilleraSmallFactor guilleraUAnalytic guilleraVAnalytic = 0 := by
  have hcross :
      guilleraUAnalytic ^ 12 * (guilleraVAnalytic ^ 12 - 16) ^ 3 -
        guilleraVAnalytic ^ 12 * (guilleraUAnalytic ^ 12 - 16) ^ 3 = 0 :=
    sub_eq_zero.mpr guilleraAnalytic_equal_invariant_cross
  rw [weberInvariant_cross_factorization] at hcross
  rcases mul_eq_zero.mp hcross with hprefix | hlarge
  · rcases mul_eq_zero.mp hprefix with hprefix | hsmall
    · rcases mul_eq_zero.mp hprefix with hprefix | hquartic
      · rcases mul_eq_zero.mp hprefix with hprefix | hplusMixed
        · rcases mul_eq_zero.mp hprefix with hprefix | hminusMixed
          · rcases mul_eq_zero.mp hprefix with hprefix | hsquares
            · rcases mul_eq_zero.mp hprefix with hneg | hadd
              · exact (guilleraUAnalytic_sub_V_ne_zero (neg_eq_zero.mp hneg)).elim
              · exact (guilleraUAnalytic_add_V_ne_zero hadd).elim
            · exact (guilleraAnalytic_sum_squares_ne_zero hsquares).elim
          · exact (guilleraAnalytic_minus_mixed_ne_zero hminusMixed).elim
        · exact (guilleraAnalytic_plus_mixed_ne_zero hplusMixed).elim
      · exact (guilleraAnalytic_quartic_factor_ne_zero hquartic).elim
    · exact hsmall
  · exact (guilleraAnalytic_large_factor_ne_zero hlarge).elim

end CM163Certificate
