import Submission.Tower.FixedPrimeNumerics
import Submission.Tower.CyclotomicThreeDiscriminant

/-!
# Fixed numerical bounds for the cyclotomic cubic base change
-/

namespace Submission.Tower.CyclotomicThreeNumerics

open NumberField
open FixedPrimeNumerics

set_option maxHeartbeats 3000000

/-- The coarse relative-discriminant estimate for adjoining `μ₃` turns the
fixed cubic certificate into the degree-six root-discriminant bound used by
the ramification-cokernel count. -/
theorem fixed_cyclotomicThree_rootDiscr_log_bound
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hdisc : (NumberField.discr F).natAbs =
      (∏ i, ExplicitPrimeFamily.r i) ^ 2) :
    Real.log (NumberField.rootDiscr (CyclotomicField 3 F)) ≤
      Real.log 3 + 16050 * Real.log 2 := by
  let K := CyclotomicField 3 F
  let DF : ℝ := ((NumberField.discr F).natAbs : ℝ)
  let DK : ℝ := ((NumberField.discr K).natAbs : ℝ)
  have hdegreeK : Module.finrank ℚ K = 6 :=
    cyclotomicThree_absolute_finrank F hcubic
  have hDFpos : 0 < DF := by
    have hnat : 0 < (NumberField.discr F).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero (K := F))
    simpa [DF] using (show (0 : ℝ) < (NumberField.discr F).natAbs by
      exact_mod_cast hnat)
  have hDKpos : 0 < DK := by
    have hnat : 0 < (NumberField.discr K).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero (K := K))
    simpa [DK] using (show (0 : ℝ) < (NumberField.discr K).natAbs by
      exact_mod_cast hnat)
  have hdiscNat := cyclotomicThree_natAbs_discr_le F hcubic
  have hdiscCast :
      ((NumberField.discr K).natAbs : ℝ) ≤
        ((3 ^ 6 * (NumberField.discr F).natAbs ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hdiscNat
  have hdiscReal : DK ≤ (3 : ℝ) ^ 6 * DF ^ 2 := by
    norm_num
    simpa [DK, DF, Nat.cast_mul, Nat.cast_pow] using hdiscCast
  have hlogDisc : Real.log DK ≤ 6 * Real.log 3 + 2 * Real.log DF := by
    calc
      Real.log DK ≤ Real.log ((3 : ℝ) ^ 6 * DF ^ 2) :=
        Real.log_le_log hDKpos hdiscReal
      _ = 6 * Real.log 3 + 2 * Real.log DF := by
        rw [Real.log_mul (pow_ne_zero 6 (by norm_num : (3 : ℝ) ≠ 0))
          (pow_ne_zero 2 hDFpos.ne'), Real.log_pow, Real.log_pow]
        norm_num
  have hrootF := fixed_rootDiscr_log_bound F hcubic hdisc
  have hrootFEq := rootDiscr_log_eq F
  rw [hcubic] at hrootFEq
  change Real.log (NumberField.rootDiscr F) = Real.log DF / 3 at hrootFEq
  have hlogDF : Real.log DF ≤ 3 * (16050 * Real.log 2) := by
    linarith only [hrootF, hrootFEq]
  have hrootKEq := rootDiscr_log_eq K
  rw [hdegreeK] at hrootKEq
  change Real.log (NumberField.rootDiscr K) = Real.log DK / 6 at hrootKEq
  rw [hrootKEq]
  nlinarith only [hlogDisc, hlogDF]

/-- Class-number ceiling for the actual cyclotomic base change of the fixed
cubic field. -/
theorem fixed_cyclotomicThree_clog_classNumber_le
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3)
    (hdisc : (NumberField.discr F).natAbs =
      (∏ i, ExplicitPrimeFamily.r i) ^ 2) :
    Nat.clog 3 (NumberField.classNumber (CyclotomicField 3 F)) ≤ 67430 :=
  fixed_degree_six_clog_classNumber_le
    (CyclotomicField 3 F)
    (cyclotomicThree_absolute_finrank F hcubic)
    (fixed_cyclotomicThree_rootDiscr_log_bound F hcubic hdisc)

end Submission.Tower.CyclotomicThreeNumerics
