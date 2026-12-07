-- Adapted from this LOT tree, o022/x0084 at 5350604, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/HeatColumns/GaussianInitial.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.GaussianMass

/-! # Initial values of the Gaussian columns -/

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry

open MeasureTheory NavierStokesR3.Comparison Filter Set
open scoped Topology

noncomputable section

/-- The normalized Gaussian tests a bounded scalar function at each point of
continuity. Only continuity at the center is needed for functions extended
by zero outside a coordinate patch. -/
theorem gaussian_initial {h : HeatSpace → ℝ} (hm : AEStronglyMeasurable h volume)
    (hc : ContinuousAt h 0) {M : ℝ} (hM : ∀ z, |h z| ≤ M) :
    Tendsto (fun t ↦ ∫ z, heatKernel t z * h z) (𝓝[>] 0) (𝓝 (h 0)) := by
  obtain ⟨C,hC,hpoly⟩ := gaussian_polynomial_envelope 1
  have hM₀ := (abs_nonneg (h 0)).trans (hM 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  let B := 2*M/δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdev (z : HeatSpace) : |h z-h 0| ≤ ε/2 + B*‖z‖ := by
    by_cases hz : ‖z‖ < δ
    · have h := hsmall (show dist z 0 < δ by simpa using hz)
      exact (le_of_lt h).trans (le_add_of_nonneg_right (mul_nonneg hB (norm_nonneg _)))
    · have hout : 2*M ≤ B*‖z‖ := by
        calc
          _ = B*δ := by dsimp [B]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hz) hB
      linarith only [abs_sub (h z) (h 0),hM z,hM 0,hout,hε]
  have htend : Tendsto (fun t : ℝ ↦ B*C*Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const.mul Real.continuous_sqrt).continuousAt
      (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds (f := fun t ↦ B*C*Real.sqrt t)
  filter_upwards [self_mem_nhdsWithin,htend.eventually_lt_const (half_pos hε)] with t ht hbound
  have ht' : 0 < t := ht
  let G := heatKernel t
  have hG := gaussian_integrable ht'
  have hG₂ := gaussian_integrable (show 0 < 2*t by positivity)
  have hh : Integrable (fun z : HeatSpace ↦ G z * h z) := by
    apply (hG.mul_const M).mono' (hG.aestronglyMeasurable.mul hm)
    apply Eventually.of_forall
    intro z
    change ‖G z * h z‖ ≤ G z * M
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg ht'.le z)]
    exact mul_le_mul_of_nonneg_left (hM z) (heatKernel_nonneg ht'.le z)
  have hx (z : HeatSpace) :
      |G z * h z - G z * h 0| ≤ (ε/2)*G z + (B*C*Real.sqrt t)*heatKernel (2*t) z := by
    have hg := heatKernel_nonneg ht'.le z
    have hp := hpoly ht' z
    rw [pow_one,pow_one] at hp
    rw [← mul_sub,abs_mul,abs_of_nonneg hg]
    calc
      _ ≤ G z * (ε/2 + B*‖z‖) := mul_le_mul_of_nonneg_left (hdev z) hg
      _ = (ε/2)*G z + B*(‖z‖ * G z) := by ring
      _ ≤ (ε/2)*G z + B*(C*Real.sqrt t*heatKernel (2*t) z) := by gcongr
      _ = _ := by ring
  have hconst : (∫ z : HeatSpace, G z * h 0) = h 0 := by
    rw [integral_mul_const,gaussian_integral ht',one_mul]
  let d z := G z * h z - G z * h 0
  have hi : Integrable d := hh.sub (hG.mul_const _)
  have hn := norm_integral_le_integral_norm (μ := volume) d
  simp only [Real.norm_eq_abs] at hn
  rw [Real.dist_eq, ← hconst, ← integral_sub hh (hG.mul_const _)]
  change |∫ z, d z| < ε
  refine hn.trans_lt ((integral_mono hi.abs ((hG.const_mul _).add (hG₂.const_mul _)) hx).trans_lt ?_)
  simp only [Pi.add_apply]
  rw [integral_add (hG.const_mul _) (hG₂.const_mul _),integral_const_mul,integral_const_mul,
    gaussian_integral ht',gaussian_integral (show 0 < 2*t by positivity)]
  linarith only [hbound]

end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
