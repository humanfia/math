import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Cover
import Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2.Cell
import Submission.Lib.BR3Phase

namespace Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2

open MeasureTheory Finset

theorem integrable_of_memLp_ball {f : Plane → ℂ} (hf : MemLp f 2)
    (V : Plane) (R : ℝ) (hfs : ∀ v, f v ≠ 0 → ‖v - V‖ ≤ R) : Integrable f := by
  let S : Set Plane := Metric.closedBall V R
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hfi : IntegrableOn f S := (hf.restrict S).integrable (by norm_num)
  have hEq : S.indicator f = f := by
    apply Set.indicator_eq_self.mpr
    intro v hv
    simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hfs v hv
  simpa only [hEq] using (integrable_indicator_iff (s := S) measurableSet_closedBall).mpr hfi

theorem volume_rectangle_lt_top (U : Plane →ₗᵢ[ℝ] Plane) (X : Plane) (s d : ℝ) :
    volume {x | Rectangle U X s d x} < ⊤ := by
  have hsub : {x | Rectangle U X s d x} ⊆
      Metric.closedBall X (2 * max |s| |d|) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_le_of_cell U X x
      ((abs_nonneg s).trans (le_max_left _ _))
      ⟨hx.1.trans ((le_abs_self s).trans (le_max_left _ _)),
        hx.2.trans ((le_abs_self d).trans (le_max_right _ _))⟩
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

/-- An integrable input has an integrable output energy on every finite
measurable output region. -/
theorem integrableOn_output_energy (φ : Plane × Plane → ℝ) (hφ : Measurable φ)
    (lam : ℝ) (f : Plane → ℂ) (hf : Integrable f) (S : Set Plane)
    (hS : volume S < ⊤) :
    IntegrableOn (fun x =>
      ‖∫ v, Complex.exp (Complex.I * ((lam * φ (x, v) : ℝ) : ℂ)) * f v‖ ^ 2) S := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  have hsm : StronglyMeasurable (fun x =>
      ∫ v, Complex.exp (Complex.I * ((lam * φ (x, v) : ℝ) : ℂ)) * f v) := by
    simpa only [mul_one] using Submission.Lib.BR3Phase.stronglyMeasurable_oscillatoryIntegral_aeInput
      hφ (measurable_const (a := (1 : ℂ))) hf.aestronglyMeasurable lam
  refine (integrable_const ((∫ v, ‖f v‖) ^ 2)).mono'
    (hsm.measurable.norm.pow_const 2).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply norm_integral_le_of_norm_le hf.norm
  exact Filter.Eventually.of_forall fun v => by
    simp only [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, le_refl]

/-- The frozen continuous estimate also controls the doubled output
rectangle, with the same input strip and frequency. -/
theorem exists_enlarged_normal_strip (hNormal : ContinuousNormalStrip)
    (R a₀ a₁ : ℝ) (A : ℕ → ℝ) (hR : 1 ≤ R) (ha₀ : 0 < a₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ) (ζ : Plane → Plane → Plane)
      (Φ : ℝ → Plane → Plane → ℝ), Phase a₀ a₁ A σ ζ Φ →
      ∀ (s d c : ℝ) (U : Plane →ₗᵢ[ℝ] Plane) (V X : Plane) (f : Plane → ℂ),
      0 < s → s ≤ 1 → 0 < d → d ≤ 1 → c ∈ Set.Icc (0 : ℝ) 1 → MemLp f 2 →
      (∀ v, f v ≠ 0 → ‖v - V‖ ≤ R ∧ |(U (v - V)) 1| ≤ s) →
      (∫ x in {x | Rectangle U X (2 * s) (2 * d) x},
        ‖∫ v, Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c x v : ℝ) : ℂ)) * f v‖ ^ 2) ≤
        C * d * s ^ 3 * ∫ v, ‖f v‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := hNormal R a₀ a₁ A hR ha₀
  refine ⟨4 * C, by positivity, ?_⟩
  intro σ ζ Φ hPhase s d c U V X f hs hs1 hd hd1 hc hf hfs
  have hfi : Integrable f := integrable_of_memLp_ball hf V R (fun v hv => (hfs v hv).1)
  have hφ : Measurable (fun q : Plane × Plane => Φ c q.1 q.2) :=
    (hPhase.2.1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  let F : Plane → ℝ := fun x =>
    ‖∫ v, Complex.exp (Complex.I * ((s ^ (-2 : ℤ) * Φ c x v : ℝ) : ℂ)) * f v‖ ^ 2
  have hFm : AEStronglyMeasurable F volume := by
    have hsm := Submission.Lib.BR3Phase.stronglyMeasurable_oscillatoryIntegral_aeInput
      hφ (measurable_const (a := (1 : ℂ))) hf.aestronglyMeasurable (s ^ (-2 : ℤ))
    simpa only [mul_one, F] using (hsm.measurable.norm.pow_const 2).aestronglyMeasurable
  have hi (b : Bool × Bool) : IntegrableOn F
      {x | Rectangle U (rectangleCoverCenter U X s d b) s d x} :=
    integrableOn_output_energy _ hφ _ f hfi _ (volume_rectangle_lt_top _ _ _ _)
  have hcov := setIntegral_le_sum_of_cover volume {x | Rectangle U X (2 * s) (2 * d) x}
    (fun b : Bool × Bool => {x | Rectangle U (rectangleCoverCenter U X s d b) s d x}) F
    (measurableSet_rectangle _ _ _ _) (fun _ => measurableSet_rectangle _ _ _ _)
    hFm (fun _ => sq_nonneg _) hi
    (fun x hx => rectangle_four_cover U X x hs.le hd.le hx)
  calc
    _ ≤ ∑ b : Bool × Bool, ∫ x in {x | Rectangle U (rectangleCoverCenter U X s d b) s d x}, F x := hcov
    _ ≤ ∑ _b : Bool × Bool, C * d * s ^ 3 * ∫ v, ‖f v‖ ^ 2 := by
      apply sum_le_sum
      intro b _
      exact hbound σ ζ Φ hPhase s d c U V (rectangleCoverCenter U X s d b) f
        hs hs1 hd hd1 hc hf hfs
    _ = _ := by simp; ring

end Submission.Obl.br3_moving_strip_cell_coherence_of_normal_l2
