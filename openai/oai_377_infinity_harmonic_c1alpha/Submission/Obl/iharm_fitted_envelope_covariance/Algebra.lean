import Mathlib
import ChallengeDeps

namespace Submission.Obl.iharm_fitted_envelope_covariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spatial (R : ℝ) (x p y : E) (t : ℝ) : E :=
  x + R • y + (R * (t - 1)) • p

lemma spatial_surjective (R : ℝ) (x p : E) (t : ℝ) (hR : R ≠ 0) :
    Function.Surjective (fun y => spatial R x p y t) := by
  intro b
  refine ⟨R⁻¹ • (b - x - (R * (t - 1)) • p), ?_⟩
  simp only [spatial, smul_smul, mul_inv_cancel₀ hR, one_smul]
  abel

lemma spatial_sub (R : ℝ) (x p y z : E) (t s : ℝ) :
    spatial R x p y (t + s) - spatial R x p z t =
      R • (y - z + s • p) := by
  dsimp [spatial]
  module

lemma frame_value (v u : E × ℝ → ℝ) (R : ℝ) (x p : E) (a : ℝ)
    (hR : R ≠ 0)
    (hfit : ∀ z : E × ℝ, u z =
      (v (spatial R x p z.1 z.2, R * z.2) - v (x, R)) / R -
        inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1))
    (y : E) (t : ℝ) :
    v (spatial R x p y t, R * t) =
      R * (u (y, t) + inner ℝ p y + (a + ‖p‖ ^ 2 / 2) * (t - 1)) +
        v (x, R) := by
  have h := hfit (y, t)
  dsimp at h
  field_simp at h
  linear_combination -h / 2

lemma forward_objective (v u : E × ℝ → ℝ) (R : ℝ) (x p : E) (a : ℝ)
    (hR : 0 < R)
    (hfit : ∀ z : E × ℝ, u z =
      (v (spatial R x p z.1 z.2, R * z.2) - v (x, R)) / R -
        inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1))
    (z : E × ℝ) (ℓ : ℝ) (hℓ : 0 < ℓ) (y : E) :
    v (spatial R x p y (z.2 + ℓ), R * z.2 + R * ℓ) -
        ‖spatial R x p y (z.2 + ℓ) - spatial R x p z.1 z.2‖ ^ 2 / (2 * (R * ℓ)) =
      R * (u (y, z.2 + ℓ) - ‖y - z.1‖ ^ 2 / (2 * ℓ)) +
        (v (spatial R x p z.1 z.2, R * z.2) - R * u z + R * a * ℓ) := by
  rw [← mul_add, frame_value v u R x p a hR.ne' hfit,
    frame_value v u R x p a hR.ne' hfit, spatial_sub]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hℓ, mul_pow, real_inner_comm p (y - z.1), inner_sub_right]
  simp only [Prod.mk.eta]
  field_simp [hR.ne', hℓ.ne']
  ring


lemma backward_objective (v u : E × ℝ → ℝ) (R : ℝ) (x p : E) (a : ℝ)
    (hR : 0 < R)
    (hfit : ∀ z : E × ℝ, u z =
      (v (spatial R x p z.1 z.2, R * z.2) - v (x, R)) / R -
        inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1))
    (z : E × ℝ) (ℓ : ℝ) (hℓ : 0 < ℓ) (y : E) :
    v (spatial R x p y (z.2 - ℓ), R * z.2 - R * ℓ) +
        ‖spatial R x p y (z.2 - ℓ) - spatial R x p z.1 z.2‖ ^ 2 / (2 * (R * ℓ)) =
      R * (u (y, z.2 - ℓ) + ‖y - z.1‖ ^ 2 / (2 * ℓ)) +
        (v (spatial R x p z.1 z.2, R * z.2) - R * u z - R * a * ℓ) := by
  rw [← mul_sub, frame_value v u R x p a hR.ne' hfit,
    frame_value v u R x p a hR.ne' hfit]
  have hd : spatial R x p y (z.2 - ℓ) - spatial R x p z.1 z.2 =
      R • (y - z.1 - ℓ • p) := by
    dsimp [spatial]
    module
  rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow,
    norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos hℓ, mul_pow, real_inner_comm p (y - z.1), inner_sub_right]
  simp only [Prod.mk.eta]
  field_simp [hR.ne', hℓ.ne']
  ring

lemma spatial_injective (R : ℝ) (x p : E) (t : ℝ) (hR : R ≠ 0) :
    Function.Injective (fun y => spatial R x p y t) := by
  intro y z h
  simp only [spatial, add_left_inj, add_right_inj] at h
  exact (smul_right_injective E hR) h

lemma spatial_barycenter (R : ℝ) (x p : E) (t : ℝ) {n : ℕ}
    (θ : Fin n → ℝ) (y : Fin n → E) (hθ : ∑ i, θ i = 1) :
    (∑ i, θ i • spatial R x p (y i) t) =
      spatial R x p (∑ i, θ i • y i) t := by
  simp only [spatial, smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, hθ, one_smul]
  congr 1
  · rw [Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_comm]
  · rw [← Finset.sum_smul, hθ, one_smul]

lemma barycentric_objective (v u : E × ℝ → ℝ) (R : ℝ) (x p : E) (a : ℝ)
    (hR : 0 < R)
    (hfit : ∀ z : E × ℝ, u z =
      (v (spatial R x p z.1 z.2, R * z.2) - v (x, R)) / R -
        inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1))
    (z : E × ℝ) (ℓ : ℝ) (hℓ : 0 < ℓ) {n : ℕ}
    (θ : Fin n → ℝ) (y : Fin n → E) (hθ : ∑ i, θ i = 1)
    (hy : ∑ i, θ i • y i = z.1) :
    (∑ i, θ i * v (spatial R x p (y i) z.2, R * z.2)) -
        (∑ i, θ i * ‖spatial R x p (y i) z.2 - spatial R x p z.1 z.2‖ ^ 2) /
          (2 * (R * ℓ)) =
      R * ((∑ i, θ i * u (y i, z.2)) -
          (∑ i, θ i * ‖y i - z.1‖ ^ 2) / (2 * ℓ)) +
        (v (spatial R x p z.1 z.2, R * z.2) - R * u z) := by
  have hv (i : Fin n) := frame_value v u R x p a hR.ne' hfit (y i) z.2
  have hd (i : Fin n) :
      ‖spatial R x p (y i) z.2 - spatial R x p z.1 z.2‖ ^ 2 =
        R ^ 2 * ‖y i - z.1‖ ^ 2 := by
    have he : spatial R x p (y i) z.2 - spatial R x p z.1 z.2 =
        R • (y i - z.1) := by dsimp [spatial]; module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow]
  have hi : (∑ i, θ i * inner ℝ p (y i)) = inner ℝ p z.1 := by
    rw [← hy, inner_sum]
    simp only [real_inner_smul_right]
  simp_rw [hv, hd]
  have hs : (∑ i, θ i *
      (R * (u (y i, z.2) + inner ℝ p (y i) +
        (a + ‖p‖ ^ 2 / 2) * (z.2 - 1)) + v (x, R))) =
      R * (∑ i, θ i * u (y i, z.2)) + R * inner ℝ p z.1 +
        R * (a + ‖p‖ ^ 2 / 2) * (z.2 - 1) + v (x, R) := by
    simp only [mul_add, Finset.sum_add_distrib]
    simp only [← mul_assoc, ← Finset.sum_mul]
    simp only [mul_assoc, mul_comm _ R, ← Finset.mul_sum, hi, hθ, one_mul]
    ring
  rw [hs]
  have hq : (∑ i, θ i * (R ^ 2 * ‖y i - z.1‖ ^ 2)) =
      R ^ 2 * ∑ i, θ i * ‖y i - z.1‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hq, frame_value v u R x p a hR.ne' hfit]
  simp only [Prod.mk.eta]
  field_simp [hR.ne', hℓ.ne']
  ring

end Submission.Obl.iharm_fitted_envelope_covariance
