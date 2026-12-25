import Submission.Obl.Forrelation__gaussian_chain_differential.Jacobian

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_differential

noncomputable section

/-- The sparse coordinate pullback of the exact block map. -/
theorem blockDifferential_basis_apply (k t : ℕ) (G : GaussianSpace k t)
    (L : BlockSpace k t →L[ℝ] ℝ) (h₀ : Fin (k + 1)) (i₀ : Fin (4 ^ t)) :
    L (blockDifferential k t G (Pi.single (h₀, i₀) 1)) =
      directWeight k t G (h₀, i₀) * L (Pi.single (h₀.castSucc, i₀) 1) +
      ∑ j, walsh t i₀ j *
        (transformedWeight k t G (h₀, j) * L (Pi.single (h₀.succ, j) 1)) := (by
  classical
  rw [blockDifferential_linear_apply]
  have hf : (∑ h : Fin (k + 1), ∑ i,
      (Pi.single (h₀, i₀) (1 : ℝ) : GaussianSpace k t) (h, i) *
        (directWeight k t G (h, i) * L (Pi.single (h.castSucc, i) 1))) =
      directWeight k t G (h₀, i₀) * L (Pi.single (h₀.castSucc, i₀) 1) := by
    simp [Pi.single_apply, Prod.mk.injEq, ite_mul, ite_and]
  rw [hf]
  have hr (h : Fin (k + 1)) (j : Fin (4 ^ t)) :
      (∑ i, walsh t i j * (Pi.single (h₀, i₀) (1 : ℝ) : GaussianSpace k t) (h, i)) =
        if h = h₀ then walsh t i₀ j else 0 := by
    by_cases hh : h = h₀
    · subst h
      simp [Pi.single_apply, mul_ite]
    · simp [Pi.single_apply, Prod.mk.injEq, hh]
  simp_rw [hr]
  simp [ite_mul, Finset.sum_ite_irrel]
  )

theorem directFactor_abs_le_one (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) : |directFactor k t G hj| ≤ 1 := by
  unfold directFactor
  split_ifs
  · norm_num
  · exact squash_abs_le_one _

theorem transformedFactor_abs_le_one (k t : ℕ) (G : GaussianSpace k t)
    (hj : Fin (k + 2) × Fin (4 ^ t)) : |transformedFactor k t G hj| ≤ 1 := by
  unfold transformedFactor
  split_ifs
  · norm_num
  · exact squash_abs_le_one _

theorem directWeight_abs_le_one (k t : ℕ) (G : GaussianSpace k t)
    (hi : Fin (k + 1) × Fin (4 ^ t)) : |directWeight k t G hi| ≤ 1 := by
  rw [directWeight, abs_mul,
    abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)]
  exact mul_le_one₀ (transformedFactor_abs_le_one k t G _) 
    (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _) (gaussian_pdf_le_one _)

theorem transformedWeight_abs_le_one (k t : ℕ) (G : GaussianSpace k t)
    (hi : Fin (k + 1) × Fin (4 ^ t)) : |transformedWeight k t G hi| ≤ 1 := by
  rw [transformedWeight, abs_mul,
    abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)]
  exact mul_le_one₀ (directFactor_abs_le_one k t G _)
    (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _) (gaussian_pdf_le_one _)

/-- The Gaussian pullback energy is controlled by four times the block energy
for any differentiable outer observable. -/
theorem block_composition_energy (k t : ℕ) (Φ : BlockSpace k t → ℝ)
    (G : GaussianSpace k t) (hΦ : DifferentiableAt ℝ Φ (blockInput k t G)) :
    (∑ i : Fin (k + 1) × Fin (4 ^ t),
      (fderiv ℝ (fun X => Φ (blockInput k t X)) G (Pi.single i 1)) ^ 2) ≤
    4 * ∑ hj : Fin (k + 2) × Fin (4 ^ t),
      (fderiv ℝ Φ (blockInput k t G) (Pi.single hj 1)) ^ 2 := by
  have hchain := hΦ.hasFDerivAt.comp G (blockInput_hasFDerivAt k t G)
  simp only [Function.comp_def] at hchain
  rw [hchain.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Fintype.sum_prod_type, blockDifferential_basis_apply]
  have H := chain_pullback_sum_sq_le k (walsh t)
    (fun v => by simpa only [walsh_symm] using walsh_sum_sq t v)
    (fun hj => fderiv ℝ Φ (blockInput k t G) (Pi.single hj 1))
    (directWeight k t G) (transformedWeight k t G)
    (directWeight_abs_le_one k t G) (transformedWeight_abs_le_one k t G)
  simpa only [Fintype.sum_prod_type] using H

/-- The exact pointwise derivative estimate needed for the frozen chain. -/
theorem latent_pointwise_energy (k t : ℕ) (G : GaussianSpace k t) :
    (∑ i : Fin (k + 1) × Fin (4 ^ t),
      (fderiv ℝ (latent k t) G (Pi.single i 1)) ^ 2) ≤
    4 * ∑ hj : Fin (k + 2) × Fin (4 ^ t),
      (fderiv ℝ (pathPolynomial t (k + 1)) (blockInput k t G) (Pi.single hj 1)) ^ 2 := by
  exact block_composition_energy k t (pathPolynomial t (k + 1)) G
    ((pathPolynomial_contDiff t (k + 1)).differentiable (by norm_num)).differentiableAt

end

end Submission.Obl.Forrelation__gaussian_chain_differential
