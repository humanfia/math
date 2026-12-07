import Submission.Lib.MonopoleVortices

/-! # Controlling the spinor deficit by signed energy -/

namespace Submission.Obl.Weinstein__boundedEnergyMonopoleFields

open Set Filter MeasureTheory
open scoped ENNReal NNReal
open Submission.Lib.MonopoleVortices

/-- The pointwise overshoot estimate bounds the error made by retaining just the
positive part of the deficit in the energy integral. The bound is uniform in r ≥ 1. -/
theorem scaled_integral_pos_deficit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {m : X → ℝ} {C r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hm : Integrable (fun x ↦ 1 - m x ^ 2) μ)
    (hupper : ∀ᵐ x ∂μ, |m x| ≤ 1 + C / r) :
    r * (∫ x, max 0 (1 - m x ^ 2) ∂μ) ≤
      r * (∫ x, 1 - m x ^ 2 ∂μ) + μ.real univ * (2 * C + C ^ 2) := by
  let d (x : X) := 1 - m x ^ 2
  have hpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hK : 0 ≤ 2 * C + C ^ 2 := by positivity
  have hovershoot : r * ((1 + C / r) ^ 2 - 1) ≤ 2 * C + C ^ 2 := calc
    _ = 2 * C + C ^ 2 / r := by field_simp; ring
    _ ≤ _ := by linarith [div_le_self (sq_nonneg C) hr]
  have hbound : ∀ᵐ x ∂μ, r * max 0 (d x) ≤ r * d x + (2 * C + C ^ 2) := by
    filter_upwards [hupper] with x hx
    have hs : m x ^ 2 ≤ (1 + C / r) ^ 2 := sq_le_sq.mpr
      ((abs_of_nonneg (by positivity : 0 ≤ 1 + C / r)).symm ▸ hx)
    rw [mul_max_of_nonneg _ _ hpos.le, mul_zero, max_le_iff]
    refine ⟨?_, by linarith⟩
    dsimp [d]
    linarith [mul_le_mul_of_nonneg_left hs hpos.le]
  have hmax : Integrable (fun x ↦ max 0 (d x)) μ := by simpa only [max_comm] using hm.pos_part
  have h := integral_mono_ae (hmax.const_mul r) ((hm.const_mul r).add (integrable_const _)) hbound
  simpa only [Pi.add_apply, integral_add (hm.const_mul r) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, d] using h

/-- Transfer the global estimate to a box whose coordinate volume is dominated by
a finite multiple of the ambient volume. Only the modulus of the spinor is needed. -/
theorem box_energy_of_signed_energy {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {e : OpenPartialHomeomorph BoxSpace M} (he : box ⊆ e.source) {J : ℝ≥0}
    (hvol : (volume.restrict box).map e ≤ (J : ℝ≥0∞) • μ)
    {u : BoxSpace → ℂ} {m : M → ℝ} (hm : Continuous m)
    (hmatch : ∀ p ∈ box, ‖u p‖ = m (e p)) {r C B : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hub : ∀ᵐ x ∂μ, |m x| ≤ 1 + C / r)
    (hsigned : r * (∫ x, 1 - m x ^ 2 ∂μ) ≤ B) :
    r * (∫ p in box, max 0 (1 - ‖u p‖ ^ 2)) ≤ J * (B + μ.real univ * (2 * C + C ^ 2)) := by
  let d (x : M) := 1 - m x ^ 2
  let g (x : M) := max 0 (d x)
  have hd : Continuous d := continuous_const.sub (hm.pow 2)
  have hg : Continuous g := continuous_const.max hd
  have hmi : Integrable d μ := hd.integrable_of_hasCompactSupport (.of_compactSpace d)
  have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  have hmeas : MeasurableSet box := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hmatch' : (∫ p in box, max 0 (1 - ‖u p‖ ^ 2)) = ∫ p in box, g (e p) :=
    setIntegral_congr_fun hmeas fun p hp ↦ by rw [hmatch p hp]
  have hmap := integral_map (μ := volume.restrict box) ((e.continuousOn.mono he).aemeasurable hmeas) hg.aestronglyMeasurable
  have hloc := integral_mono_measure hvol (f := g) (ae_of_all _ fun _ ↦ le_max_left ..)
    (hgi.smul_measure (c := (J : ℝ≥0∞)) (by simp))
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at hloc
  have hglobal := scaled_integral_pos_deficit μ hC hr hmi hub
  rw [hmatch', ← hmap]
  calc
    _ ≤ r * (J * ∫ x, g x ∂μ) := mul_le_mul_of_nonneg_left hloc (by linarith)
    _ = J * (r * ∫ x, g x ∂μ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hglobal.trans (add_le_add_left hsigned _)) J.2

end Submission.Obl.Weinstein__boundedEnergyMonopoleFields
