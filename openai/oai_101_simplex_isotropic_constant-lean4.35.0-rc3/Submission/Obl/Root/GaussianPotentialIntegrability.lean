import Submission.Obl.Root.ConvexGradientLimit
import Submission.Obl.Root.FenchelTransport

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal
namespace Submission.Obl.Root

lemma norm_lipschitz_growth {E Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Y]
    {F : E → Y} {K : ℝ≥0} (hF : LipschitzWith K F) (x : E) :
    ‖F x‖ ≤ (K : ℝ) * ‖x‖ + ‖F 0‖ := by
  calc
    ‖F x‖ ≤ ‖F x - F 0‖ + ‖F 0‖ := by simpa only [add_comm] using norm_le_insert' (F x) (F 0)
    _ ≤ _ := add_le_add (by simpa [dist_eq_norm] using hF.dist_le_mul x 0) le_rfl

lemma potential_norm_bound {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ≥0}
    (hφ : ContDiff ℝ 1 φ) (hLip : LipschitzWith K (gradient φ)) (x) :
    ‖φ x‖ ≤ ‖φ 0‖ + (K : ℝ) * ‖x‖ ^ 2 + ‖gradient φ 0‖ * ‖x‖ := by
  have hd : ‖φ x - φ 0‖ ≤ ((K : ℝ) * ‖x‖ + ‖gradient φ 0‖) * ‖x‖ := by
    rw [potential_difference_eq_integral_fderiv hφ x]
    have hb (t : ℝ) (ht : t ∈ Set.uIoc 0 1) :
        ‖fderiv ℝ φ (t • x) x‖ ≤ ((K : ℝ) * ‖x‖ + ‖gradient φ 0‖) * ‖x‖ := by
      have ht01 : 0 < t ∧ t ≤ 1 := by
        simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] using ht
      have ht' : 0 ≤ t ∧ t ≤ 1 := ⟨ht01.1.le, ht01.2⟩
      have htx : ‖t • x‖ ≤ ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht'.2
      calc
        ‖fderiv ℝ φ (t • x) x‖ = ‖inner ℝ (gradient φ (t • x)) x‖ := by rw [inner_gradient_left]
        _ ≤ ‖gradient φ (t • x)‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ ((K : ℝ) * ‖x‖ + ‖gradient φ 0‖) * ‖x‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact (norm_lipschitz_growth hLip (t • x)).trans
            (add_le_add (mul_le_mul_of_nonneg_left htx K.coe_nonneg) le_rfl)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
  calc
    ‖φ x‖ ≤ ‖φ 0‖ + ‖φ x - φ 0‖ := norm_le_insert' _ _
    _ ≤ ‖φ 0‖ + (((K : ℝ) * ‖x‖ + ‖gradient φ 0‖) * ‖x‖) := add_le_add le_rfl hd
    _ = _ := by ring

lemma gaussian_integrable_potential {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ≥0}
    (hφ : ContDiff ℝ 1 φ) (hLip : LipschitzWith K (gradient φ)) :
    Integrable φ (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 IsGaussian.memLp_two_id
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin m) =>
      ‖φ 0‖ + (K : ℝ) * ‖x‖ ^ 2 + ‖gradient φ 0‖ * ‖x‖)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    ((integrable_const _).add (hi2.const_mul _)).add (IsGaussian.integrable_id.norm.const_mul _)
  exact hi.mono' hφ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (potential_norm_bound hφ hLip))

lemma gaussian_integrable_correlation {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {K : ℝ≥0}
    (hF : LipschitzWith K F) :
    Integrable (fun x => inner ℝ x (F x)) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 IsGaussian.memLp_two_id
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin m) =>
      (K : ℝ) * ‖x‖ ^ 2 + ‖F 0‖ * ‖x‖) (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (hi2.const_mul _).add (IsGaussian.integrable_id.norm.const_mul _)
  apply hi.mono' ((continuous_id.inner hF.continuous).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => calc
    ‖inner ℝ x (F x)‖ ≤ ‖x‖ * ‖F x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * ((K : ℝ) * ‖x‖ + ‖F 0‖) :=
      mul_le_mul_of_nonneg_left (norm_lipschitz_growth hF x) (norm_nonneg _)
    _ = _ := by ring
end Submission.Obl.Root
