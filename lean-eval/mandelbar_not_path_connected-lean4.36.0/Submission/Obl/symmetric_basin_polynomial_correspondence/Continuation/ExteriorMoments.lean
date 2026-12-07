import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.AnnulusInversion
import Submission.LeanPool.LeanComplexAnalysis.UnivalentFunctions.ClassS

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Function Topology Metric Complex MeasureTheory
open scoped Real ContDiff

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

noncomputable section

def inverseQuadraticTerm (h : ℂ → ℂ) (z : ℂ) : ℂ := z⁻¹ ^ 2 * h z⁻¹

theorem inv_mem_unitBall_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) : z⁻¹ ∈ ball (0 : ℂ) 1 := by
  simpa only [mem_ball, dist_zero_right, norm_inv] using inv_lt_one_of_one_lt₀ hz

theorem inverseQuadraticTerm_analyticAt {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) {z : ℂ} (hz : 1 < ‖z‖) :
    AnalyticAt ℂ (inverseQuadraticTerm h) z := by
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  exact ((analyticAt_inv hn).pow 2).mul
    ((hh z⁻¹ (inv_mem_unitBall_of_one_lt_norm hz)).comp (analyticAt_inv hn))

/-- The inverse-coordinate term divided by the coordinate has a primitive
on the whole exterior disk. This is the vanishing angular moment. -/
theorem inverseQuadraticTerm_div_hasPrimitive {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) :
    ∃ P : ℂ → ℂ, ∀ z, 1 < ‖z‖ →
      HasDerivAt P (z⁻¹ * inverseQuadraticTerm h z) z := by
  let k : ℂ → ℂ := fun w => w * h w
  have hk : AnalyticOn ℂ k (ball 0 1) := (analyticOnNhd_id.mul hh).analyticOn
  let A := LeanPool.LeanComplexAnalysis.primitiveOnBall k
  refine ⟨fun z => -A z⁻¹, fun z hz => ?_⟩
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hd := (LeanPool.LeanComplexAnalysis.hasDerivAt_primitiveOnBall k hk z⁻¹
    (inv_mem_unitBall_of_one_lt_norm hz)).comp z (hasDerivAt_inv hn)
  convert hd.neg using 1
  · rfl
  · dsimp [inverseQuadraticTerm, k]
    rw [inv_pow]
    ring

/-- The corresponding circle integral vanishes at every exterior radius. -/
theorem circleIntegral_inv_inverseQuadraticTerm {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) {R : ℝ} (hR : 1 < R) :
    (∮ z in C(0, R), z⁻¹ * inverseQuadraticTerm h z) = 0 := by
  obtain ⟨P, hP⟩ := inverseQuadraticTerm_div_hasPrimitive hh
  apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt (zero_lt_one.trans hR).le
    (f := P)
  intro z hz
  have hn : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
  exact (hP z (hn ▸ hR)).hasDerivWithinAt

/-- The ordinary area mean of the inverse-coordinate derivative term is
zero. Stokes reduces it to the preceding angular moment. -/
theorem integral_inverseQuadraticTerm_eq_zero {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) {r R : ℝ} (hr : 1 < r) (hrR : r ≤ R) :
    (∫ z in closedAnnulus r R, inverseQuadraticTerm h z) = 0 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hR : 1 < R := hr.trans_le hrR
  have hF (z : ℂ) (hz : z ∈ closedAnnulus r R) :
      AnalyticAt ℂ (inverseQuadraticTerm h) z :=
    inverseQuadraticTerm_analyticAt hh (hr.trans_le (closedAnnulus_norm.mp hz).1)
  have hu : ContDiffOn ℝ 1
      (fun z => (starRingEnd ℂ) z * inverseQuadraticTerm h z) (closedAnnulus r R) := by
    intro z hz
    exact (Complex.conjCLE.contDiff.contDiffAt.mul
      (((hF z hz).contDiffAt).restrict_scalars ℝ)).contDiffWithinAt
  have hcircle (t : ℝ) (ht : 1 < t) :
      (∮ z in C(0, t), (starRingEnd ℂ) z * inverseQuadraticTerm h z) = 0 := by
    calc
      _ = (t : ℂ) ^ 2 * (∮ z in C(0, t), z⁻¹ * inverseQuadraticTerm h z) := by
        rw [← circleIntegral.integral_const_mul]
        apply circleIntegral.integral_congr (zero_lt_one.trans ht).le
        intro z hz
        dsimp only
        rw [conj_eq_radius_sq_mul_inv (zero_lt_one.trans ht) hz]
        ring
      _ = 0 := by rw [circleIntegral_inv_inverseQuadraticTerm hh ht, mul_zero]
  have hs := RS.circleIntegral_sub_circleIntegral_eq_two_mul_I_mul_integral_wirtingerDbar
    hr0 hrR hu
  have he : (∫ z in closedAnnulus r R,
      RS.wirtingerDbar (fun w => (starRingEnd ℂ) w * inverseQuadraticTerm h w) z) =
      ∫ z in closedAnnulus r R, inverseQuadraticTerm h z :=
    setIntegral_congr_fun (isCompact_closedAnnulus r R).measurableSet
      (fun z hz => wirtingerDbar_conj_mul (hF z hz).differentiableAt)
  change _ = 2 * I * ∫ z in closedAnnulus r R, _ at hs
  rw [he, hcircle R hR, hcircle r hr, sub_self] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)

/-- Squaring the norm of the reciprocal quadratic coordinate produces
exactly inversion's area Jacobian. -/
theorem norm_inv_sq_sq (z : ℂ) : ‖z⁻¹ ^ 2‖ ^ 2 = ‖z‖⁻¹ ^ 4 := by
  rw [norm_pow, norm_inv, ← pow_mul]

/-- The nonzero inverse-quadratic moment is the derivative coefficient at
infinity. -/
theorem integral_inverseQuadraticTerm_conj_inv_sq {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball 0 1)) {r R : ℝ} (hr : 1 < r) (hrR : r ≤ R) :
    (∫ z in closedAnnulus r R,
      inverseQuadraticTerm h z * (starRingEnd ℂ) (z⁻¹ ^ 2)) =
      (π * (r⁻¹ ^ 2 - R⁻¹ ^ 2) : ℝ) * h 0 := by
  have he (z : ℂ) : inverseQuadraticTerm h z * (starRingEnd ℂ) (z⁻¹ ^ 2) =
      (‖z‖⁻¹ ^ 4 : ℝ) • h z⁻¹ := by
    rw [inverseQuadraticTerm, mul_right_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, norm_inv_sq_sq, real_smul]
  simp_rw [he]
  apply integral_inv_holomorphic_moment (zero_lt_one.trans hr) hrR
  exact hh.mono ((closedBall_subset_ball (inv_lt_one_of_one_lt₀ hr)))

end

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
