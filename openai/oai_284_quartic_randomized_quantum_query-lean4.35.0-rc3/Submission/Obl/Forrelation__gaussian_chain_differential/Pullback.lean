import Submission.Obl.Forrelation__gaussian_chain_differential.Chain

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_differential

noncomputable section

/-- Each latent link affects its two adjacent blocks.  The isometry of the
kernel and the two-term square inequality give the factor four. -/
theorem chain_pullback_sum_sq_le {I : Type*} [Fintype I] (k : ℕ)
    (H : I → I → ℝ)
    (hH : ∀ v : I → ℝ, (∑ i, (∑ j, H i j * v j) ^ 2) = ∑ i, v i ^ 2)
    (P : Fin (k + 2) × I → ℝ) (A B : Fin (k + 1) × I → ℝ)
    (hA : ∀ x, |A x| ≤ 1) (hB : ∀ x, |B x| ≤ 1) :
    (∑ h : Fin (k + 1), ∑ i,
      (A (h, i) * P (h.castSucc, i) +
        ∑ j, H i j * (B (h, j) * P (h.succ, j))) ^ 2) ≤
      4 * ∑ x, P x ^ 2 := by
  have hfirst := sum_sq_mul_le A (fun x => P (x.1.castSucc, x.2)) hA
  have hsecond := sum_sq_mul_le B (fun x => P (x.1.succ, x.2)) hB
  simp only [Fintype.sum_prod_type] at hfirst hsecond ⊢
  have hsplit :
      (∑ h : Fin (k + 1), ∑ i,
        (A (h, i) * P (h.castSucc, i) +
          ∑ j, H i j * (B (h, j) * P (h.succ, j))) ^ 2) ≤
      2 * (∑ h : Fin (k + 1), ∑ i, (A (h, i) * P (h.castSucc, i)) ^ 2) +
      2 * (∑ h : Fin (k + 1), ∑ i,
        (∑ j, H i j * (B (h, j) * P (h.succ, j))) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro h _
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (A (h, i) * P (h.castSucc, i) -
      ∑ j, H i j * (B (h, j) * P (h.succ, j)))]
  simp_rw [hH] at hsplit
  have hleft : (∑ h : Fin (k + 1), ∑ i, P (h.castSucc, i) ^ 2) ≤
      ∑ h : Fin (k + 2), ∑ i, P (h, i) ^ 2 := by
    conv_rhs => rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hright : (∑ h : Fin (k + 1), ∑ i, P (h.succ, i) ^ 2) ≤
      ∑ h : Fin (k + 2), ∑ i, P (h, i) ^ 2 := by
    conv_rhs => rw [Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _)
  linarith

end

end Submission.Obl.Forrelation__gaussian_chain_differential
