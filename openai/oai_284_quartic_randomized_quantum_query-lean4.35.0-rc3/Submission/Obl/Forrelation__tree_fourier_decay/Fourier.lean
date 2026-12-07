import Submission.Obl.Forrelation__tree_fourier_decay.Potential

namespace Submission.Obl.Forrelation__tree_fourier_decay

open scoped BigOperators

variable {n : ℕ}

noncomputable def fourier (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  mean (fun a => f a * character S a)

noncomputable def level (f : (Fin n → Bool) → ℝ) (ell : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ell, |fourier f S|

noncomputable def dualCoeff (f : (Fin n → Bool) → ℝ) (ell : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  if S.card = ell then if 0 ≤ fourier f S then 1 else -1 else 0

theorem dualCoeff_empty (f : (Fin n → Bool) → ℝ) {ell : ℕ} (hell : 0 < ell) :
    dualCoeff f ell ∅ = 0 := by
  simp [dualCoeff, Ne.symm (Nat.ne_of_gt hell)]

theorem dualCoeff_mul (f : (Fin n → Bool) → ℝ) (ell : ℕ) (S : Finset (Fin n)) :
    dualCoeff f ell S * fourier f S = if S.card = ell then |fourier f S| else 0 := by
  unfold dualCoeff
  split_ifs with hS hf
  · simp [abs_of_nonneg hf]
  · simp [abs_of_neg (lt_of_not_ge hf)]
  · simp

theorem mean_mul_polynomial (f : (Fin n → Bool) → ℝ) (c : Finset (Fin n) → ℝ) :
    mean (fun a => f a * polynomial c a) = ∑ S, c S * fourier f S := by
  unfold polynomial
  simp_rw [Finset.mul_sum, mul_left_comm (f _) (c _)]
  rw [mean_sum]
  simp only [mean_mul, fourier]

theorem dual_pairing (T : QueryComplexity.DecisionTree n) (ell : ℕ) :
    pairing T (dualCoeff (fun a => if T.eval a then 1 else 0) ell) =
      level (fun a => if T.eval a then 1 else 0) ell := by
  unfold pairing
  rw [mean_mul_polynomial]
  simp_rw [dualCoeff_mul]
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = ell)) =
      (Finset.univ : Finset (Fin n)).powersetCard ell := by ext; simp
  rw [he]
  rfl

theorem dualCoeff_evenpow (f : (Fin n → Bool) → ℝ) (ell : ℕ) {q : ℕ} (hq : 0 < q)
    (S : Finset (Fin n)) :
    dualCoeff f ell S ^ (2 * q) = if S.card = ell then 1 else 0 := by
  unfold dualCoeff
  split_ifs <;> simp [pow_mul, Nat.ne_of_gt hq]

theorem dual_potential (f : (Fin n → Bool) → ℝ) {ell q : ℕ} (hell : 0 < ell)
    (hq : 0 < q) (K : ℝ) :
    potential q K (dualCoeff f ell) = K ^ (ell - 1) * (n.choose ell : ℝ) := by
  classical
  unfold potential
  simp_rw [dualCoeff_evenpow f ell hq, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have he : ((Finset.univ.erase ∅).filter (fun S : Finset (Fin n) => S.card = ell)) =
      (Finset.univ : Finset (Fin n)).powersetCard ell := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by intro he; simp [he] at h; omega, h⟩⟩
  rw [he]
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ell, K ^ (S.card - 1)) =
        ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard ell, K ^ (ell - 1) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    _ = K ^ (ell - 1) * (n.choose ell : ℝ) := by simp [mul_comm]

end Submission.Obl.Forrelation__tree_fourier_decay
