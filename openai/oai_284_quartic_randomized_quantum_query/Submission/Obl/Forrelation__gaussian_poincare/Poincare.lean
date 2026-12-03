import Submission.Obl.Forrelation__gaussian_poincare.Analytic
import Submission.Obl.Forrelation__gaussian_poincare.Variance
import Submission.Obl.Forrelation__gaussian_poincare.Path

open MeasureTheory


namespace Submission.Obl.Forrelation__gaussian_poincare

/-- The analytic rotation proof, with the probabilistic energy calculation as input. -/
lemma poincare_of_rotation_energy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {C : ℝ}
    (hf : ContDiff ℝ 1 f) (hbound : ∀ x, |f x| ≤ 1)
    (hslice : ∀ t : ℝ, Integrable (fun z : E × E =>
      (fderiv ℝ f (ContinuousLinearMap.rotation t z).1
        (ContinuousLinearMap.rotation t z).2) ^ 2) (μ.prod μ))
    (henergy : ∀ t : ℝ, (∫ z : E × E,
      (fderiv ℝ f (ContinuousLinearMap.rotation t z).1
        (ContinuousLinearMap.rotation t z).2) ^ 2 ∂μ.prod μ) = C) :
    (∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) ≤ 4 * C := by
  have hLp : MemLp f 2 μ := MemLp.of_bound hf.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hbound x)
  have hends : Integrable (fun z : E × E => (f z.2 - f z.1) ^ 2) (μ.prod μ) :=
    ((hLp.comp_snd μ).sub (hLp.comp_fst μ)).integrable_sq
  have hderiv (z : E × E) (t : ℝ) :
      HasDerivAt (fun s => f (ContinuousLinearMap.rotation s z).1)
        (fderiv ℝ f (ContinuousLinearMap.rotation t z).1
          (ContinuousLinearMap.rotation t z).2) t :=
    hasDerivAt_comp_rotation hf z t
  have hcont (z : E × E) : Continuous (fun t : ℝ =>
      fderiv ℝ f (ContinuousLinearMap.rotation t z).1
        (ContinuousLinearMap.rotation t z).2) := by
    simpa only [Function.comp_def] using
      (continuous_rotated_derivative hf).comp (Continuous.prodMk_left (X := ℝ) z)
  have hend : Integrable (fun z : E × E =>
      (f (ContinuousLinearMap.rotation (Real.pi / 2) z).1 -
        f (ContinuousLinearMap.rotation 0 z).1) ^ 2) (μ.prod μ) := by
    simpa only [ContinuousLinearMap.rotation_apply, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, zero_smul, one_smul,
      zero_add, add_zero] using hends
  have hmeas : AEStronglyMeasurable (fun z : ℝ × (E × E) =>
      (fderiv ℝ f (ContinuousLinearMap.rotation z.1 z.2).1
        (ContinuousLinearMap.rotation z.1 z.2).2) ^ 2)
      ((volume.restrict (Set.uIoc 0 (Real.pi / 2))).prod (μ.prod μ)) :=
    ((continuous_rotated_derivative hf).pow 2).aestronglyMeasurable
  have hpath := integral_sq_sub_le_of_constant_energy
    (μ := μ.prod μ)
    (g := fun t z => f (ContinuousLinearMap.rotation t z).1)
    (g' := fun t z => fderiv ℝ f (ContinuousLinearMap.rotation t z).1
      (ContinuousLinearMap.rotation t z).2)
    (a := 0) (b := Real.pi / 2) (C := C)
    (by positivity) hderiv hcont hend hmeas hslice henergy
  have hpair : (∫ z : E × E, (f z.2 - f z.1) ^ 2 ∂μ.prod μ) =
      2 * ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := by
    simpa only [sub_sq_comm] using integral_prod_sq_sub
      (hLp.integrable (by norm_num)) hLp.integrable_sq
  have hC : 0 ≤ C := by
    rw [← henergy 0]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hconst : (Real.pi / 2) ^ 2 ≤ 4 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  simp only [ContinuousLinearMap.rotation_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_zero, Real.sin_zero, zero_smul, one_smul, zero_add, add_zero, sub_zero] at hpath
  rw [hpair] at hpath
  have hc := mul_le_mul_of_nonneg_right hconst hC
  nlinarith

end Submission.Obl.Forrelation__gaussian_poincare
