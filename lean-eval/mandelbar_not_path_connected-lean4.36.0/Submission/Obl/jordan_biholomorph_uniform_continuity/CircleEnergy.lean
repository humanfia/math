import Submission.Port.RealIrreducible
import Submission.Obl.jordan_biholomorph_uniform_continuity.RadialEnergy
import Submission.Obl.jordan_biholomorph_uniform_continuity.CurveEnergy

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

lemma polar_eq_circleMap (x : ℂ) (r θ : ℝ) :
    x + Complex.polarCoord.symm (r, θ) = circleMap x r θ := by
  rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]

lemma norm_deriv_comp_circleMap {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (x : ℂ) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : circleMap x r θ ∈ U) :
    ‖deriv (f ∘ circleMap x r) θ‖ = r * ‖deriv f (circleMap x r θ)‖ := by
  have hd := ((hf.differentiableAt (hU.mem_nhds hθ)).hasDerivAt).scomp θ
    (hasDerivAt_circleMap x r θ)
  rw [hd.deriv]
  simp [abs_of_nonneg hr]

/-- Displacement along any circular subarc staying inside the domain is controlled by its energy. -/
lemma sq_dist_image_circle_interval_le {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (x : ℂ) {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b)
    (hpath : MapsTo (circleMap x r) (Icc a b) U) :
    dist (f (circleMap x r a)) (f (circleMap x r b)) ^ 2 ≤
      (b - a) * r ^ 2 * ∫ θ in a..b, ‖deriv f (circleMap x r θ)‖ ^ 2 := by
  have hFc : ContinuousOn (f ∘ circleMap x r) (Icc a b) :=
    hf.continuousOn.comp (continuous_circleMap x r).continuousOn hpath
  have hFd : DifferentiableOn ℝ (f ∘ circleMap x r) (Ioo a b) := by
    intro θ hθ
    exact (((hf.differentiableAt (hU.mem_nhds (hpath (Ioo_subset_Icc_self hθ)))).hasDerivAt).scomp θ
      (hasDerivAt_circleMap x r θ)).differentiableAt.differentiableWithinAt
  have hg : ContinuousOn (fun θ => r * ‖deriv f (circleMap x r θ)‖) (Icc a b) :=
    continuousOn_const.mul (((hf.deriv hU).continuousOn.comp
      (continuous_circleMap x r).continuousOn hpath).norm)
  have h := sq_norm_sub_le_intervalIntegral_sq hab hFc hFd hg
    (fun θ hθ => (norm_deriv_comp_circleMap hU hf x hr (hpath (Ioo_subset_Icc_self hθ))).le)
  simpa only [Function.comp_apply, mul_pow, intervalIntegral.integral_const_mul,
    ← mul_assoc, dist_eq_norm, norm_sub_rev] using h

/-- The same estimate bounded by the total circular energy. Thus every individual subarc of a
small-energy circle has small image diameter, even when the circle meets the domain in many arcs. -/
lemma ofReal_sq_dist_image_circle_interval_le {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (x : ℂ) {r a b : ℝ} (hr : 0 ≤ r) (hab : a ≤ b)
    (ha : -Real.pi < a) (hb : b < Real.pi)
    (hpath : MapsTo (circleMap x r) (Icc a b) U) :
    ENNReal.ofReal (dist (f (circleMap x r a)) (f (circleMap x r b)) ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r ^ 2 *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          energyDensity U f (x + Complex.polarCoord.symm (r, θ)) := by
  have hq : ContinuousOn (fun θ => ‖deriv f (circleMap x r θ)‖ ^ 2) (Icc a b) :=
    (((hf.deriv hU).continuousOn.comp (continuous_circleMap x r).continuousOn hpath).norm).pow 2
  have hqi : IntervalIntegrable (fun θ => ‖deriv f (circleMap x r θ)‖ ^ 2) volume a b :=
    hq.intervalIntegrable_of_Icc hab
  have henergy : ENNReal.ofReal (∫ θ in a..b, ‖deriv f (circleMap x r θ)‖ ^ 2) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        energyDensity U f (x + Complex.polarCoord.symm (r, θ)) := by
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hqi.1 (Filter.Eventually.of_forall (fun θ => sq_nonneg _))]
    have heq : (∫⁻ θ in Ioc a b, ENNReal.ofReal (‖deriv f (circleMap x r θ)‖ ^ 2)) =
        ∫⁻ θ in Ioc a b, energyDensity U f (x + Complex.polarCoord.symm (r, θ)) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro θ hθ
      dsimp only
      rw [polar_eq_circleMap, energyDensity, indicator_of_mem (hpath (Ioc_subset_Icc_self hθ))]
    rw [heq]
    apply lintegral_mono_set
    intro θ hθ
    exact ⟨ha.trans hθ.1, hθ.2.trans_lt hb⟩
  calc
    _ ≤ ENNReal.ofReal ((b - a) * r ^ 2 *
        ∫ θ in a..b, ‖deriv f (circleMap x r θ)‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal (sq_dist_image_circle_interval_le hU hf x hr hab hpath)
    _ = ENNReal.ofReal (b - a) * ENNReal.ofReal r ^ 2 *
        ENNReal.ofReal (∫ θ in a..b, ‖deriv f (circleMap x r θ)‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg r)),
        ENNReal.ofReal_mul (sub_nonneg.mpr hab), ENNReal.ofReal_pow hr]
    _ ≤ _ := by
      gcongr
      linarith

/-- On some arbitrarily small circle, all circular intervals contained in the domain have
uniformly small image diameter. This is the analytic output of the length-area argument. -/
lemma exists_circle_small_image_intervals {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    (hb : Bornology.IsBounded (f '' U)) (x : ℂ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 R, ∀ a b : ℝ, -Real.pi < a → b < Real.pi → a ≤ b →
      MapsTo (circleMap x r) (Icc a b) U →
      dist (f (circleMap x r a)) (f (circleMap x r b)) < ε := by
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hbudget : 0 < ε ^ 2 / (2 * Real.pi) := div_pos (sq_pos_of_pos hε) hpi
  obtain ⟨r, hr, hsmall⟩ := exists_small_circle_deriv_energy hU hf hinj hb x hR hbudget
  refine ⟨r, hr, ?_⟩
  intro a b ha hb hab hpath
  have hdist := ofReal_sq_dist_image_circle_interval_le hU hf x hr.1.le hab ha hb hpath
  have hstrict : ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r ^ 2 *
      (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        energyDensity U f (x + Complex.polarCoord.symm (r, θ))) < ENNReal.ofReal (ε ^ 2) := by
    calc
      _ = (ENNReal.ofReal r ^ 2 * (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          energyDensity U f (x + Complex.polarCoord.symm (r, θ)))) *
          ENNReal.ofReal (2 * Real.pi) := by ac_rfl
      _ < ENNReal.ofReal (ε ^ 2 / (2 * Real.pi)) * ENNReal.ofReal (2 * Real.pi) :=
        ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hpi).ne' ENNReal.ofReal_ne_top hsmall
      _ = ENNReal.ofReal (ε ^ 2) := by
        rw [← ENNReal.ofReal_mul hbudget.le, div_mul_cancel₀ _ hpi.ne']
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp
    ((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp (hdist.trans_lt hstrict))

end Submission.Obl.jordan_biholomorph_uniform_continuity
