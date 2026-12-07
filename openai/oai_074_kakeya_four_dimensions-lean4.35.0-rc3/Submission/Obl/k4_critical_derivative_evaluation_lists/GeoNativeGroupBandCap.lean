import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoNativeGroupGeometry

/- Adapted from this LOT tree, obligation o107, session x0353, commit 96bcaa7b51cc,
   file Submission/Obl/k4_finite_narrowness_path_improvement/NativeGroupBandCap.lean (namespace and imports renamed only). -/

/-! The original joint native cap gives the active polynomial-band cap in a
fixed initial-position/velocity group, with its original palette weight. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_scalar_coefficient_clustering

theorem original_native_group_band_cap
    {Y Pal : Type*} [MeasurableSpace Y] [MeasurableSpace Pal]
    [MeasurableSingletonClass Pal] [DecidableEq Pal]
    (μ : Measure Y) [IsFiniteMeasure μ] (U : Set Y) (hU : MeasurableSet U)
    (b : Y → Fin 6 → ℝ) (time : Y → ℝ) (velocity : Y → Pal) (z : Pal)
    (hb : Measurable b) (htm : Measurable time) (hvm : Measurable velocity)
    (L : Fin 4 → ℝ) (c : Coeff) (p : Fin 3 → ℝ) (m H D K δ r d C πz : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hK : 2 ≤ K) (hδ : 0 < δ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hC : 0 ≤ C) (hπ : 0 ≤ πz)
    (hδH : δ ≤ H / 2) (hδD : K * δ ≤ D) (hδr : 9 * δ ≤ r)
    (hm : |m| ≤ 1) (hvp : |p 2| ≤ K) (hcenter : |p 0 + m * p 2| ≤ K)
    (hL : ∀ i : Fin 3, |L i.succ| ≤ K) (hc : ‖c‖ ≤ K + r) (hc2 : |c 2| ≤ r)
    (hunit : ∀ y ∈ U, time y ∈ Set.Icc (0 : ℝ) 1)
    (htime : ∀ y ∈ U, |time y - m| ≤ H / 2)
    (hZ₀ : ∀ y ∈ U, |b y 0 - p 0| ≤ D)
    (hY₀ : ∀ y ∈ U, |b y 1 - p 1| ≤ D)
    (hvel : ∀ y ∈ U, |b y 3 - p 2| ≤ D)
    (hdef : ∀ y ∈ U, |b y 4 + b y 0| ≤ D)
    (hvelocity : ∀ y ∈ U, velocity y = z)
    (hband : ∀ y ∈ U,
      |affineResidualIntercept L (b y) + time y * affineResidualSlope L (b y) -
        quadratic c (time y)| ≤ 3 * r)
    (hcap : ∀ (j : Fin 3 → ℤ) (n : ℤ),
      μ {y | baseGridCode δ (nativeHorizontalLine (b y) (time y)) = j ∧
        ⌊(b y 2 + time y * b y 5) / r⌋ = n ∧ velocity y = z} ≤
          ENNReal.ofReal (C * δ ^ 3 * r ^ d * πz)) :
    μ U ≤ ENNReal.ofReal (81920 * C * K * H * D ^ 2 * r ^ d * πz) := by
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hbc (i : Fin 6) : Measurable (fun y => b y i) := (measurable_pi_apply i).comp hb
  let point := fun y => nativeHorizontalLine (b y) (time y)
  let value := fun y => b y 2 + time y * b y 5
  have hpointm : Measurable point := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact htm
    · exact (hbc 0).add (htm.mul (hbc 3))
    · exact (hbc 1).add (htm.mul (hbc 4))
  have hvaluem : Measurable value := (hbc 2).add (htm.mul (hbc 5))
  have hmesh : 3 * (3 * K) * δ ≤ K * r := by
    nlinarith only [mul_le_mul_of_nonneg_left hδr hK0]
  have hpoint : ∀ y ∈ U, point y ∈ contactOuterBox m p H (2 * D) (5 * D) := by
    intro y hy
    exact native_group_mem_contact_rectangle (b y) p m H D (time y) hD hm
      (hunit y hy) (htime y hy) (hZ₀ y hy) (hY₀ y hy) (hvel y hy) (hdef y hy)
  have hfit : ∀ y ∈ U,
      |value y - affineBaseEval (shiftedNativeAffine L c) (point y)| ≤ 2 * K * r := by
    intro y hy
    rw [native_affine_band_residual_identity]
    exact (quadratic_band_to_affine_center c (time y)
      (affineResidualIntercept L (b y) + time y * affineResidualSlope L (b y)) r
      (hunit y hy) hc2 (hband y hy)).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hr.le])
  have hh := original_joint_cap_contact_rectangle μ U hU point value velocity z
    hpointm hvaluem hvm (shiftedNativeAffine L c) p m H (2 * D) (5 * D) K (3 * K)
    δ r C (r ^ d) πz hH (by positivity) (by positivity) hK1 (by positivity) hC
    (Real.rpow_nonneg hr.le _) hπ hδ hr hδH
    (by linarith) (by linarith) hm hvp hcenter
    (shiftedNativeAffine_slope_bound L c K r hK1 hr1 hc hL) hmesh hpoint hfit hvelocity hcap
  convert hh using 1
  congr 1
  ring

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
