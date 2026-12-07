import Submission.CM163PairAlgebra

set_option warningAsError false

noncomputable section

open Complex

namespace CM163Certificate

open Degree41Analytic WeberSystemCertificate

/-- Guillera's Weber-coordinate form of the classical modular invariant. -/
def weberInvariant (x : ℂ) : ℂ := (x ^ 12 - 16) ^ 3 / x ^ 12

theorem weberPhase_pow_96 : weberPhase ^ 96 = 1 := by
  rw [show 96 = 48 * 2 by norm_num, pow_mul,
    Degree41Analytic.weberPhase_pow_48]
  norm_num

theorem weberPhase_pow_312 : weberPhase ^ 312 = -1 := by
  rw [show 312 = 24 * 13 by norm_num, pow_mul, weberPhase_pow_24]
  norm_num

theorem guilleraVAnalytic_pow_twelve :
    guilleraVAnalytic ^ 12 = weberF tau163 ^ 24 := by
  simp only [guilleraVAnalytic, guilleraState, stateValue, phaseExponent,
    kindValue]
  norm_num
  rw [show ((weberPhase ^ 4 * weberF tau163) ^ 2) ^ 12 =
      weberPhase ^ 96 * weberF tau163 ^ 24 by ring,
    weberPhase_pow_96, one_mul]

theorem guilleraUAnalytic_pow_twelve :
    guilleraUAnalytic ^ 12 = signedZ tau163 := by
  rw [guilleraUAnalytic_eq_f2_state_sq]
  simp only [stateValue, phaseExponent, kindValue, signedZ]
  norm_num
  rw [show ((weberPhase ^ 13 * weberF2 tau163) ^ 2) ^ 12 =
      weberPhase ^ 312 * weberF2 tau163 ^ 24 by ring,
    weberPhase_pow_312]
  ring

theorem signedZ_ne_zero (z : UpperHalfPlane) : signedZ z ≠ 0 := by
  exact neg_ne_zero.mpr (pow_ne_zero 24 (weberF2_ne_zero z))

theorem signedZ_cubic (z : UpperHalfPlane) :
    signedZ z ^ 3 - 48 * signedZ z ^ 2 +
        signedPairSum z * signedZ z - 4096 = 0 := by
  rw [← signedSum_eq_48 z, ← signedProduct_eq_4096 z]
  simp only [signedSum, signedPairSum, signedProduct]
  ring

theorem signedZ_weber_rational_identity (z : UpperHalfPlane) :
    (signedZ z - 16) ^ 3 / signedZ z = 768 - signedPairSum z := by
  field_simp [signedZ_ne_zero z]
  linear_combination signedZ_cubic z

theorem jClassical_eq_guilleraVAnalytic :
    jClassical tau163 = weberInvariant guilleraVAnalytic := by
  rw [weberInvariant, guilleraVAnalytic_pow_twelve,
    jClassical_eq_weberF]

theorem jClassical_eq_guilleraUAnalytic :
    jClassical tau163 = weberInvariant guilleraUAnalytic := by
  rw [weberInvariant, guilleraUAnalytic_pow_twelve,
    jClassical_eq_768_sub_signedPairSum,
    ← signedZ_weber_rational_identity]

theorem guilleraAnalytic_equal_invariant :
    weberInvariant guilleraUAnalytic = weberInvariant guilleraVAnalytic := by
  rw [← jClassical_eq_guilleraUAnalytic,
    jClassical_eq_guilleraVAnalytic]

theorem guilleraUAnalytic_ne_zero : guilleraUAnalytic ≠ 0 := by
  rw [guilleraUAnalytic_eq_f2_state_sq]
  apply pow_ne_zero
  simp only [stateValue, phaseExponent, kindValue]
  exact mul_ne_zero (pow_ne_zero _ weberPhase_ne_zero)
    (weberF2_ne_zero tau163)

theorem guilleraVAnalytic_ne_zero : guilleraVAnalytic ≠ 0 := by
  apply pow_ne_zero
  simp only [guilleraState, stateValue, phaseExponent, kindValue]
  exact mul_ne_zero (pow_ne_zero _ weberPhase_ne_zero)
    (weberF_ne_zero tau163)

/-- The cross-multiplied complete equal-invariant equation. -/
theorem guilleraAnalytic_equal_invariant_cross :
    guilleraUAnalytic ^ 12 * (guilleraVAnalytic ^ 12 - 16) ^ 3 =
      guilleraVAnalytic ^ 12 * (guilleraUAnalytic ^ 12 - 16) ^ 3 := by
  have h := guilleraAnalytic_equal_invariant
  unfold weberInvariant at h
  rw [div_eq_div_iff (pow_ne_zero 12 guilleraUAnalytic_ne_zero)
    (pow_ne_zero 12 guilleraVAnalytic_ne_zero)] at h
  simpa [mul_comm] using h.symm

end CM163Certificate
