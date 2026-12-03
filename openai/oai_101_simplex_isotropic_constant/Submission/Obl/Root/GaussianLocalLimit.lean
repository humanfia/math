import Submission.Obl.Root.GaussianMeasure
import Submission.Obl.Root.LocalIntegralLimit

open MeasureTheory ProbabilityTheory Filter Topology Metric

namespace Submission.Obl.Root

lemma gaussianKernel_nonneg {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    0 ≤ gaussianKernel x := (Real.exp_pos _).le

lemma gaussianKernel_le_one {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    gaussianKernel x ≤ 1 := by
  apply Real.exp_le_one_iff.2
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num)

/-- Gaussian integration on a set is dominated by Lebesgue integration, with the
explicit maximum of the Gaussian density. -/
theorem gaussian_setIntegral_nonneg_le {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : MeasurableSet S)
    (hf : IntegrableOn f S volume) (hf0 : ∀ x, 0 ≤ f x) :
    (∫ x in S, f x ∂stdGaussian (EuclideanSpace ℝ (Fin m))) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ m * ∫ x in S, f x := by
  let c : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ m
  have hc : 0 ≤ c := by dsimp [c]; positivity
  rw [stdGaussian_eq_withDensity, restrict_withDensity hS]
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin m) =>
      ENNReal.ofReal (c * gaussianKernel x)) := by unfold gaussianKernel; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg hc (gaussianKernel_nonneg _)), smul_eq_mul]
  calc
    _ ≤ ∫ x in S, c * f x := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => mul_nonneg (mul_nonneg hc (gaussianKernel_nonneg x)) (hf0 x))
        (hf.const_mul c)
      exact Filter.Eventually.of_forall fun x =>
        mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (gaussianKernel_le_one x) hc)
          (hf0 x)
    _ = _ := integral_const_mul c _

/-- Local Lebesgue convergence plus a uniform bound implies global Gaussian convergence. -/
theorem gaussian_integral_zero_of_local_bounded
    {m : ℕ} {α : Type*} {l : Filter α}
    {f : α → EuclideanSpace ℝ (Fin m) → ℝ} {B : ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) (stdGaussian (EuclideanSpace ℝ (Fin m))))
    (hf0 : ∀ n x, 0 ≤ f n x) (hbound : ∀ n x, f n x ≤ B)
    (hint : ∀ n, ∀ r : ℕ, IntegrableOn (f n) (Metric.closedBall 0 r) volume)
    (hloc : ∀ r : ℕ, Tendsto (fun n => ∫ x in Metric.closedBall 0 r, f n x) l (𝓝 0)) :
    (∀ n, Integrable (f n) (stdGaussian (EuclideanSpace ℝ (Fin m)))) ∧
      Tendsto (fun n => ∫ x, f n x ∂stdGaussian (EuclideanSpace ℝ (Fin m))) l (𝓝 0) := by
  have hmono : Monotone (fun r : ℕ => Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) := by
    intro i j hij x hx
    change dist x 0 ≤ (j : ℝ)
    exact (show dist x 0 ≤ (i : ℝ) from hx).trans (by exact_mod_cast hij)
  apply tendsto_integral_zero_of_exhaustion
    (S := fun r : ℕ => Metric.closedBall 0 r) hf hf0 hbound (integrable_const B)
    (fun _ => isClosed_closedBall.measurableSet) hmono (Metric.iUnion_closedBall_nat 0)
  intro r
  apply squeeze_zero (fun n => integral_nonneg (hf0 n))
    (fun n => gaussian_setIntegral_nonneg_le isClosed_closedBall.measurableSet (hint n r) (hf0 n))
  simpa using (hloc r).const_mul (((Real.sqrt (2 * Real.pi))⁻¹) ^ m)

end Submission.Obl.Root
