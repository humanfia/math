import Submission.Obl.iharm_jensen_extremizing_sequence.Definitions

open scoped BigOperators

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma variance_nonneg {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (y : Fin n → E) : 0 ≤ variance θ y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hθ i) (sq_nonneg _)

lemma radius_nonneg {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E) :
    0 ≤ radius θ y := Real.sqrt_nonneg _

lemma radius_sq {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (y : Fin n → E) : radius θ y ^ 2 = variance θ y :=
  Real.sq_sqrt (variance_nonneg hθ y)

lemma defect_eq_zero_of_radius_eq_zero {v : E × ℝ → ℝ} {t : ℝ}
    {n : ℕ} {θ : Fin n → ℝ} {y : Fin n → E}
    (hθ : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1)
    (hz : radius θ y = 0) : defect v t θ y = 0 := by
  have hv : variance θ y = 0 := by
    rw [← radius_sq (fun i => (hθ i).le) y, hz, sq, zero_mul]
  have heq (i : Fin n) : y i = mean θ y := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hθ j).le (sq_nonneg _))).mp hv i
      (Finset.mem_univ i)
    have hn : ‖y i - mean θ y‖ ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left (hθ i).ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))
  simp only [defect, heq, ← Finset.sum_mul, hsum, one_mul, sub_self]

lemma mean_affine {n : ℕ} {θ : Fin n → ℝ} (hsum : ∑ i, θ i = 1)
    (y : Fin n → E) (x : E) (R : ℝ) :
    mean θ (fun i => x + R • y i) = x + R • mean θ y := by
  simp only [mean, smul_add, Finset.sum_add_distrib, smul_smul]
  rw [← Finset.sum_smul, hsum, one_smul]
  congr 1
  simp only [mul_comm (θ _) R, ← smul_smul, Finset.smul_sum]

lemma mean_normalize {n : ℕ} {θ : Fin n → ℝ} (hsum : ∑ i, θ i = 1)
    (y : Fin n → E) (R : ℝ) :
    mean θ (fun i => R⁻¹ • (y i - mean θ y)) = 0 := by
  simp only [mean, smul_sub, smul_smul, Finset.sum_sub_distrib]
  have hleft : ∑ i, (θ i * R⁻¹) • y i = R⁻¹ • mean θ y := by
    simp only [mean, Finset.smul_sum, smul_smul, mul_comm R⁻¹]
  rw [hleft, ← Finset.sum_smul, ← Finset.sum_mul, hsum, one_mul]
  exact sub_self _

lemma variance_normalize {n : ℕ} {θ : Fin n → ℝ} (hsum : ∑ i, θ i = 1)
    (y : Fin n → E) (R : ℝ) :
    variance θ (fun i => R⁻¹ • (y i - mean θ y)) = variance θ y / R ^ 2 := by
  simp only [variance, mean_normalize hsum, sub_zero, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inv_pow]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma defect_fittedFrame {n : ℕ} {θ : Fin n → ℝ} (hsum : ∑ i, θ i = 1)
    (v : E × ℝ → ℝ) (t R : ℝ) (p : E) (a : ℝ) (y : Fin n → E)
    (hR : R ≠ 0) :
    defect (fittedFrame v (mean θ y) t R p a) 1 θ
      (fun i => R⁻¹ • (y i - mean θ y)) = defect v t θ y / R := by
  have hx (i : Fin n) : mean θ y + R • (R⁻¹ • (y i - mean θ y)) = y i := by
    rw [smul_smul, mul_inv_cancel₀ hR, one_smul, add_sub_cancel]
  have hlinear : ∑ i, θ i * inner ℝ p (R⁻¹ • (y i - mean θ y)) = 0 := by
    simp_rw [← real_inner_smul_right]
    rw [← inner_sum]
    change inner ℝ p (mean θ (fun i => R⁻¹ • (y i - mean θ y))) = 0
    rw [mean_normalize hsum, inner_zero_right]
  simp only [defect, mean_normalize hsum, fittedFrame, sub_self, zero_smul,
    add_zero, mul_zero, sub_zero, hx, inner_zero_right, smul_zero]
  simp only [mul_sub, Finset.sum_sub_distrib, hlinear]
  simp only [mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum, one_mul, sub_div, sub_zero]
  simp only [← mul_div_assoc, ← Finset.sum_div, zero_div, sub_zero]

end Submission.Obl.iharm_jensen_extremizing_sequence
