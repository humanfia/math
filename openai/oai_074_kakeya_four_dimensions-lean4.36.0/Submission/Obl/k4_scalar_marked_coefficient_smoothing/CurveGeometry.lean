import Submission.Obl.k4_scalar_marked_coefficient_smoothing.NoiseSupport
import Submission.Obl.k4_scalar_coefficient_clustering.Evaluation
import Submission.Lib.K4ModelReduction.Perturbation

namespace Submission.Obl.k4_scalar_marked_coefficient_smoothing

open MeasureTheory Set

noncomputable def xCoefficients (b : Coeff) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => b (i.natAdd 2))

theorem xCoefficients_norm_le {b : Coeff} {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ i, |b i| ≤ R) : ‖xCoefficients b‖ ≤ 2 * R := by
  have hsq : ‖xCoefficients b‖ ^ 2 ≤ 3 * R ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 3, R ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := (sq_le_sq₀ (abs_nonneg (b (i.natAdd 2))) hR).mpr (hb (i.natAdd 2))
        simpa only [sq_abs, xCoefficients] using hi
      _ = 3 * R ^ 2 := by simp
  nlinarith [norm_nonneg (xCoefficients b)]

theorem curveX_coefficient_error {b b' : Coeff} {t e : ℝ}
    (he : 0 ≤ e) (hbb' : ∀ i, |b i - b' i| ≤ e) (ht : t ∈ Icc (0 : ℝ) 1) :
    |curveX id b t - curveX id b' t| ≤ 6 * e := by
  have heq : xCoefficients (b - b') = xCoefficients b - xCoefficients b' := by ext i; rfl
  have hnorm : ‖xCoefficients b - xCoefficients b'‖ ≤ 2 * e := by
    rw [← heq]
    exact xCoefficients_norm_le he hbb'
  have h := Submission.Obl.k4_scalar_coefficient_clustering.quadratic_difference_le
    (a := xCoefficients b) (b := xCoefficients b') ht
  change |curveX id b t - curveX id b' t| ≤ 3 * ‖xCoefficients b - xCoefficients b'‖ at h
  linarith

theorem curveX_time_error {b : Coeff} {t t' K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i, |b i| ≤ K) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    |curveX id b t - curveX id b t'| ≤ 6 * K * |t - t'| := by
  have h := Submission.Obl.k4_scalar_coefficient_clustering.quadratic_time_lipschitz
    (xCoefficients_norm_le hK hb) ht ht'
  change |curveX id b t - curveX id b t'| ≤ 3 * (2 * K) * |t - t'| at h
  nlinarith

theorem curveY_coefficient_error {b b' : Coeff} {t e : ℝ}
    (hbb' : ∀ i, |b i - b' i| ≤ e) (ht : t ∈ Icc (0 : ℝ) 1) :
    |curveY id b t - curveY id b' t| ≤ 2 * e := by
  have h4 : 4 * e / 4 = e := by ring
  have h2 : 4 * e / 2 = 2 * e := by ring
  have h0 : dist (b 0) (b' 0) ≤ (4 * e) / 4 := by
    simpa only [Real.dist_eq, h4] using hbb' 0
  have h1 : dist (b 1) (b' 1) ≤ (4 * e) / 4 := by
    simpa only [Real.dist_eq, h4] using hbb' 1
  have h := Submission.Lib.K4ModelReduction.affine_perturbation_dist_le h0 h1 ht
  simpa [Real.dist_eq, smul_eq_mul, curveY, h2] using h

theorem curveY_time_error {b : Coeff} {t t' K : ℝ} (hb : |b 1| ≤ K) :
    |curveY id b t - curveY id b t'| ≤ K * |t - t'| := by
  have heq : curveY id b t - curveY id b t' = (t - t') * b 1 := by dsimp [curveY]; ring
  rw [heq, abs_mul]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem same_timeCell_error {J : ℕ} (hJ : 0 < J) {z : Fin J} {t t' σ : ℝ}
    (hscale : 1 ≤ (J : ℝ) * σ) (ht : t ∈ timeCell J z) (ht' : t' ∈ timeCell J z) :
    |t - t'| ≤ σ := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hd := Real.dist_le_of_mem_Icc
    (show t ∈ Icc ((z : ℝ) / J) (((z : ℝ) + 1) / J) from ⟨ht.1, ht.2.le⟩)
    (show t' ∈ Icc ((z : ℝ) / J) (((z : ℝ) + 1) / J) from ⟨ht'.1, ht'.2.le⟩)
  have hwidth : ((z : ℝ) + 1) / J - (z : ℝ) / J = 1 / (J : ℝ) := by ring
  rw [Real.dist_eq, hwidth] at hd
  exact hd.trans ((div_le_iff₀ hJr).mpr (by nlinarith))

/-- Noise and fine rounding, followed by a same-cell time change, move each
scalar observation by at most a polynomial coefficient bound times sigma. -/
theorem noisy_trajectory_error {b b₀ b' : Coeff} {K σ δ t t' : ℝ}
    (hK : 1 ≤ K) (hσ : 0 ≤ σ) (hδσ : δ ≤ σ)
    (hb : ∀ i, |b i| ≤ K) (hround : ∀ i, |b i - b₀ i| ≤ δ)
    (hnoise : b' ∈ coefficientBox σ b₀)
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hdt : |t - t'| ≤ σ) :
    |curveY id b' t - curveY id b t'| ≤ 18 * K * σ ∧
    |curveX id b' t - curveX id b t'| ≤ 18 * K * σ := by
  have hdiff (i : Fin 5) : |b' i - b i| ≤ 2 * σ := by
    have hni : |b' i - b₀ i| ≤ σ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hnoise i).1)]
      linarith [(hnoise i).2]
    have htri := abs_sub_le (b' i) (b₀ i) (b i)
    rw [abs_sub_comm (b₀ i) (b i)] at htri
    linarith [hround i]
  have hσK : σ ≤ K * σ := by simpa using mul_le_mul_of_nonneg_right hK hσ
  have hYcoef := curveY_coefficient_error hdiff ht
  have hXcoef := curveX_coefficient_error (by positivity) hdiff ht
  have hYtime : |curveY id b t - curveY id b t'| ≤ K * σ :=
    (curveY_time_error (hb 1)).trans (mul_le_mul_of_nonneg_left hdt (by linarith))
  have hXtime : |curveX id b t - curveX id b t'| ≤ 6 * K * σ :=
    (curveX_time_error (by linarith) hb ht ht').trans
      (mul_le_mul_of_nonneg_left hdt (by linarith))
  constructor
  · have htri := abs_sub_le (curveY id b' t) (curveY id b t) (curveY id b t')
    nlinarith
  · have htri := abs_sub_le (curveX id b' t) (curveX id b t) (curveX id b t')
    nlinarith

end Submission.Obl.k4_scalar_marked_coefficient_smoothing
