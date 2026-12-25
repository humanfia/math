import Submission.Obl.iharm_fitted_envelope_covariance.Algebra

namespace Submission.Obl.iharm_fitted_envelope_covariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def baryValues (f : E × ℝ → ℝ) (ℓ : ℝ) (z : E × ℝ) : Set ℝ :=
  {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
    (∀ i, 0 < θ i) ∧ (∑ i, θ i) = 1 ∧ (∑ i, θ i • y i) = z.1 ∧
      s = (∑ i, θ i * f (y i, z.2)) - (∑ i, θ i * ‖y i - z.1‖ ^ 2) / (2 * ℓ)}

lemma baryValues_nonempty (f : E × ℝ → ℝ) (ℓ : ℝ) (z : E × ℝ) :
    (baryValues f ℓ z).Nonempty := by
  refine ⟨f z, 1, (fun _ => 1), (fun _ => z.1), ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num
  · simp
  · simp
  · simp

lemma baryValues_affine (v u : E × ℝ → ℝ) (R : ℝ) (x p : E) (a : ℝ)
    (hR : 0 < R)
    (hfit : ∀ z : E × ℝ, u z =
      (v (spatial R x p z.1 z.2, R * z.2) - v (x, R)) / R -
        inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1))
    (z : E × ℝ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    baryValues v (R * ℓ) (spatial R x p z.1 z.2, R * z.2) =
      (fun s => R * s + (v (spatial R x p z.1 z.2, R * z.2) - R * u z)) ''
        baryValues u ℓ z := by
  classical
  ext s
  constructor
  · rintro ⟨n, θ, w, hpos, hθ, hw, rfl⟩
    choose y hy using fun i => spatial_surjective R x p z.2 hR.ne' (w i)
    have hmean : (∑ i, θ i • y i) = z.1 := by
      apply spatial_injective R x p z.2 hR.ne'
      dsimp only at hy ⊢
      rw [← spatial_barycenter R x p z.2 θ y hθ]
      simpa only [hy] using hw
    refine ⟨_, ⟨n, θ, y, hpos, hθ, hmean, rfl⟩, ?_⟩
    symm
    simpa only [hy] using
      barycentric_objective v u R x p a hR hfit z ℓ hℓ θ y hθ hmean
  · rintro ⟨s, ⟨n, θ, y, hpos, hθ, hmean, rfl⟩, rfl⟩
    refine ⟨n, θ, (fun i => spatial R x p (y i) z.2), hpos, hθ, ?_, ?_⟩
    · simpa only [hmean] using spatial_barycenter R x p z.2 θ y hθ
    · exact (barycentric_objective v u R x p a hR hfit z ℓ hℓ θ y hθ hmean).symm

end Submission.Obl.iharm_fitted_envelope_covariance
