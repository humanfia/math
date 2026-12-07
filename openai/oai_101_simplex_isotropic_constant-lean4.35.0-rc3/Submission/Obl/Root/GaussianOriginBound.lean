import Submission.Obl.Root.TransportCompactness
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace Submission.Obl.Root
lemma gaussian_integrable_of_lipschitz {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} (hF : LipschitzWith K F) :
    Integrable F (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin m) => K * ‖x‖ + ‖F 0‖)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (IsGaussian.integrable_id.norm.const_mul (K : ℝ)).add (integrable_const _)
  apply hi.mono' hF.continuous.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  calc
    ‖F x‖ ≤ ‖F x - F 0‖ + ‖F 0‖ := by simpa only [add_comm] using norm_le_insert' (F x) (F 0)
    _ ≤ K * ‖x‖ + ‖F 0‖ := add_le_add (by simpa [dist_eq_norm] using hF.dist_le_mul x 0) le_rfl

lemma gaussian_lipschitz_origin_bound {m : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} (hF : LipschitzWith K F) :
    ‖F 0‖ ≤ ‖∫ x, F x ∂stdGaussian (EuclideanSpace ℝ (Fin m))‖ +
      K * ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin m))
  have hi : Integrable F μ := gaussian_integrable_of_lipschitz hF
  have he : F 0 - ∫ x, F x ∂μ = ∫ x, F 0 - F x ∂μ := by
    rw [integral_sub (integrable_const _) hi]
    simp
  calc
    ‖F 0‖ ≤ ‖∫ x, F x ∂μ‖ + ‖F 0 - ∫ x, F x ∂μ‖ := norm_le_insert' _ _
    _ ≤ ‖∫ x, F x ∂μ‖ + K * ∫ x, ‖x‖ ∂μ := by
      apply add_le_add le_rfl
      rw [he]
      calc
        ‖∫ x, F 0 - F x ∂μ‖ ≤ ∫ x, ‖F 0 - F x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, (K : ℝ) * ‖x‖ ∂μ := by
          apply integral_mono ((integrable_const _).sub hi).norm
            (IsGaussian.integrable_id.norm.const_mul (K : ℝ))
          intro x
          simpa [dist_eq_norm] using hF.dist_le_mul 0 x
        _ = _ := integral_const_mul _ _

/-- A common Gaussian mean bound controls values at zero for a uniformly
Lipschitz transport family, hence supplies locally uniform subsequences. -/
theorem transport_subsequence_of_bounded_mean {m : ℕ}
    {F : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {K : ℝ≥0} {M : ℝ} (hF : ∀ n, LipschitzWith K (F n))
    (hmean : ∀ n, ‖∫ x, F n x ∂stdGaussian (EuclideanSpace ℝ (Fin m))‖ ≤ M) :
    ∃ G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      LipschitzWith K G ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformly (fun n => F (σ n)) G atTop := by
  have hB (n) : ‖F n 0‖ ≤ M + K * ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    (gaussian_lipschitz_origin_bound (hF n)).trans (add_le_add (hmean n) le_rfl)
  obtain ⟨G, hG, _, σ, hσ, hlim⟩ := exists_locallyUniform_subseq_of_lipschitz hF hB
  exact ⟨G, hG, σ, hσ, hlim⟩

end Submission.Obl.Root
