import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.SmoothingDerivative

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open MeasureTheory Set Filter Topology

/-- A normalized bump at scale `t` has a uniformly bounded rescaled density. -/
theorem scaled_normed_bump_bound {m : ℕ} (φ : ContDiffBump (0 : Fin m → ℝ))
    {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hin : φ.rIn = t * ρ)
    (y : Fin m → ℝ) :
    t ^ m * φ.normed volume y ≤ ((2 * ρ) ^ m)⁻¹ := by
  have hvol : volume.real (Metric.closedBall (0 : Fin m → ℝ) φ.rIn) =
      (2 * φ.rIn) ^ m := by
    rw [Measure.real, Real.volume_pi_closedBall _ φ.rIn_pos.le, Fintype.card_fin]
    exact ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (by norm_num) φ.rIn_pos.le) _)
  have hb := φ.normed_le_div_measure_closedBall_rIn (μ := volume) y
  rw [hvol, hin] at hb
  calc
    _ ≤ t ^ m * (1 / (2 * (t * ρ)) ^ m) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg ht.le _)
    _ = ((2 * ρ) ^ m)⁻¹ := by
      have heq : 2 * (t * ρ) = t * (2 * ρ) := by ring
      rw [heq, mul_pow]
      field_simp [ht.ne', hρ.ne']

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]

/-- Translation and positive dilation put a convolution error in fixed offset coordinates. -/
theorem smooth_shift_sub_eq_scaled_integral (φ : ContDiffBump (0 : X))
    {F : X → ℝ} (hF : Measurable F) {M : ℝ} (hbound : ∀ x, ‖F x‖ ≤ M)
    (x e : X) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    smooth φ F (x + t • e) - a =
      ∫ ξ, (t ^ Module.finrank ℝ X * φ.normed volume (t • (e - ξ))) *
        (F (x + t • ξ) - a) := by
  have hFi : Integrable (fun y => φ.normed volume y * F (x + t • e - y)) := by
    apply (φ.integrable_normed.mul_const M).mono'
    · exact (φ.continuous_normed.measurable.mul
        (hF.comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro y
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y)]
      exact mul_le_mul_of_nonneg_left (hbound _) (φ.nonneg_normed y)
  have hconst : (∫ y, φ.normed volume y * a) = a := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  have heq : smooth φ F (x + t • e) - a =
      ∫ y, φ.normed volume y * (F (x + t • e - y) - a) := by
    calc
      _ = (∫ y, φ.normed volume y * F (x + t • e - y)) -
          ∫ y, φ.normed volume y * a := by rw [smooth_eq_integral, hconst]
      _ = _ := by
        rw [← integral_sub hFi (φ.integrable_normed.mul_const a)]
        apply integral_congr_ae
        filter_upwards with y
        ring
  rw [heq]
  let H : X → ℝ := fun y => φ.normed volume y * (F (x + t • e - y) - a)
  have hscale : (∫ y, H y) = t ^ Module.finrank ℝ X * ∫ η, H (t • η) := by
    have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure X)
      (fun η => H (t • η)) ht.le
    simpa only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, smul_eq_mul] using h
  change (∫ y, H y) = _
  rw [hscale, ← integral_const_mul,
    ← integral_sub_left_eq_self (fun η => t ^ Module.finrank ℝ X * H (t • η)) volume e]
  apply integral_congr_ae
  filter_upwards with ξ
  have halg : x + t • e - t • (e - ξ) = x + t • ξ := by module
  simp only [H, halg]
  ring

/-- A rescaled bounded kernel is dominated by the unweighted offset average. -/
theorem abs_smooth_shift_sub_le (φ : ContDiffBump (0 : X))
    {F : X → ℝ} (hF : Measurable F) {M : ℝ} (hbound : ∀ x, ‖F x‖ ≤ M)
    (x e : X) {t : ℝ} (ht : 0 < t) (a : ℝ) {S : Set X} (hS : MeasurableSet S)
    {B : ℝ} (hB : 0 ≤ B)
    (hkernel : ∀ ξ, t ^ Module.finrank ℝ X * φ.normed volume (t • (e - ξ)) ≤ B)
    (hsupport : ∀ ξ, φ.normed volume (t • (e - ξ)) ≠ 0 → ξ ∈ S)
    (herror : IntegrableOn (fun ξ => |F (x + t • ξ) - a|) S) :
    |smooth φ F (x + t • e) - a| ≤ B * ∫ ξ in S, |F (x + t • ξ) - a| := by
  rw [smooth_shift_sub_eq_scaled_integral φ hF hbound x e ht a]
  have hi : Integrable (S.indicator (fun ξ => |F (x + t • ξ) - a|)) :=
    (integrable_indicator_iff hS).mpr herror
  calc
    _ ≤ ∫ ξ, B * S.indicator (fun ξ => |F (x + t • ξ) - a|) ξ := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (hi.const_mul B)
      apply Filter.Eventually.of_forall
      intro ξ
      by_cases hξ : ξ ∈ S
      · rw [Set.indicator_of_mem hξ, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg ht.le _) (φ.nonneg_normed _)),
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hkernel ξ) (abs_nonneg _)
      · have hz : φ.normed volume (t • (e - ξ)) = 0 := by
          by_contra hn
          exact hξ (hsupport ξ hn)
        simp [hz, hξ]
    _ = B * ∫ ξ in S, |F (x + t • ξ) - a| := by
      rw [integral_const_mul, integral_indicator hS]

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
