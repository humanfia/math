import Mathlib
import ChallengeDeps

open LeanEval.KnotTheory.Quadrisecant
open MeasureTheory

namespace Submission.Obl.qsec_c1_isotopy_of_clean_crossing

/-- Symmetric box averaging requires only a continuous input to produce a C¹ curve. -/
noncomputable def boxAverage (ε : ℝ) (f : ℝ → Space) (t : ℝ) : Space :=
  (2 * ε)⁻¹ • ∫ u in (t - ε)..(t + ε), f u

theorem boxAverage_eq_fixedIntegral (ε : ℝ) (f : ℝ → Space) (t : ℝ) :
    boxAverage ε f t = (2 * ε)⁻¹ • ∫ u in (-ε)..ε, f (t + u) := by
  rw [intervalIntegral.integral_comp_add_left]
  rfl

theorem hasDerivAt_boxAverage {f : ℝ → Space} (hf : Continuous f) (ε t : ℝ) :
    HasDerivAt (boxAverage ε f) ((2 * ε)⁻¹ • (f (t + ε) - f (t - ε))) t := by
  have hplus := (hf.integral_hasStrictDerivAt 0 (t + ε)).hasDerivAt.scomp t
    ((hasDerivAt_id t).add_const ε)
  have hminus := (hf.integral_hasStrictDerivAt 0 (t - ε)).hasDerivAt.scomp t
    ((hasDerivAt_id t).sub_const ε)
  have h := (hplus.sub hminus).const_smul ((2 * ε)⁻¹)
  simp only [one_smul] at h
  have heq : (fun x => (2 * ε)⁻¹ •
      ((∫ u in (0 : ℝ)..(x + ε), f u) - ∫ u in (0 : ℝ)..(x - ε), f u)) =
      boxAverage ε f := by
    funext x
    rw [intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    rfl
  change HasDerivAt (fun x => (2 * ε)⁻¹ •
    ((∫ u in (0 : ℝ)..(x + ε), f u) - ∫ u in (0 : ℝ)..(x - ε), f u)) _ t at h
  rwa [heq] at h

theorem deriv_boxAverage {f : ℝ → Space} (hf : Continuous f) (ε t : ℝ) :
    deriv (boxAverage ε f) t = (2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) :=
  (hasDerivAt_boxAverage hf ε t).deriv

theorem differentiable_boxAverage {f : ℝ → Space} (hf : Continuous f) (ε : ℝ) :
    Differentiable ℝ (boxAverage ε f) :=
  fun t => (hasDerivAt_boxAverage hf ε t).differentiableAt

theorem continuous_deriv_boxAverage {f : ℝ → Space} (hf : Continuous f) (ε : ℝ) :
    Continuous (deriv (boxAverage ε f)) := by
  simp_rw [show deriv (boxAverage ε f) =
    fun t => (2 * ε)⁻¹ • (f (t + ε) - f (t - ε)) from funext (deriv_boxAverage hf ε)]
  exact ((hf.comp (continuous_id.add continuous_const)).sub
    (hf.comp (continuous_id.sub continuous_const))).const_smul ((2 * ε)⁻¹)

theorem contDiff_boxAverage {f : ℝ → Space} (hf : Continuous f) (ε : ℝ) :
    ContDiff ℝ 1 (boxAverage ε f) :=
  contDiff_one_iff_deriv.mpr ⟨differentiable_boxAverage hf ε, continuous_deriv_boxAverage hf ε⟩

/-- Averaging commutes with translation by a period. -/
theorem periodic_boxAverage {f : ℝ → Space} {P : ℝ}
    (hf : Function.Periodic f P) (ε : ℝ) : Function.Periodic (boxAverage ε f) P := by
  intro t
  simp only [boxAverage_eq_fixedIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  change f (t + P + u) = f (t + u)
  rw [show t + P + u = (t + u) + P by ring, hf]

/-- Joint continuity is preserved by a fixed-width box average. -/
theorem continuous_boxAverage_family {F : ℝ → ℝ → Space}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ => boxAverage ε (fun t => F t p.2) p.1) := by
  simp_rw [boxAverage_eq_fixedIntegral]
  have hi : Continuous (fun p : ℝ × ℝ => ∫ u in (-ε)..ε, F (p.1 + u) p.2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hF.comp ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)
  exact hi.const_smul ((2 * ε)⁻¹)

/-- The derivative of the averaged family is jointly continuous without differentiating F. -/
theorem continuous_deriv_boxAverage_family {F : ℝ → ℝ → Space}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ => deriv (boxAverage ε (fun t => F t p.2)) p.1) := by
  have hslice (s : ℝ) : Continuous (fun t => F t s) :=
    hF.comp (continuous_id.prodMk continuous_const)
  simp_rw [deriv_boxAverage (hslice _)]
  exact ((hF.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub
    (hF.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd))).const_smul ((2 * ε)⁻¹)

/-- The average lies within every uniform error bound on its averaging window. -/
theorem norm_boxAverage_sub_le {f : ℝ → Space} (hf : Continuous f)
    {ε c t : ℝ} (hε : 0 < ε)
    (hclose : ∀ u ∈ Set.Icc (t - ε) (t + ε), ‖f u - f t‖ ≤ c) :
    ‖boxAverage ε f t - f t‖ ≤ c := by
  have hε' : 0 < 2 * ε := by positivity
  have heq : boxAverage ε f t - f t =
      (2 * ε)⁻¹ • ∫ u in (t - ε)..(t + ε), f u - f t := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    rw [show t + ε - (t - ε) = 2 * ε by ring, smul_sub,
      smul_smul, inv_mul_cancel₀ hε'.ne', one_smul]
    rfl
  have hbound : ‖∫ u in (t - ε)..(t + ε), f u - f t‖ ≤ c * (2 * ε) := by
    calc
      ‖∫ u in (t - ε)..(t + ε), f u - f t‖ ≤ c * |t + ε - (t - ε)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        rw [Set.uIoc_of_le (by linarith : t - ε ≤ t + ε)] at hu
        exact hclose u ⟨hu.1.le, hu.2⟩
      _ = c * (2 * ε) := by
        rw [show t + ε - (t - ε) = 2 * ε by ring, abs_of_pos hε']
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε'.le)]
  calc
    (2 * ε)⁻¹ * ‖∫ u in (t - ε)..(t + ε), f u - f t‖ ≤
      (2 * ε)⁻¹ * (c * (2 * ε)) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hε'.le)
    _ = c := by field_simp

end Submission.Obl.qsec_c1_isotopy_of_clean_crossing
