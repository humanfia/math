import Submission.Obl.iharm_fitted_envelope_covariance.Barycentric
import Submission.Obl.iharm_fitted_envelope_covariance.Extrema

namespace Submission.Obl.iharm_fitted_envelope_covariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma envelope_values_of_bounded
    (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ)
    (hP : ∀ r f z, P r f z =
      sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r)))
    (hM : ∀ r f z, M r f z =
      sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r)))
    (hC : ∀ r f z, C r f z = sSup (baryValues f r z))
    (v u : E × ℝ → ℝ) (R : ℝ) (x p : E) (a : ℝ) (hR : 0 < R)
    (hfit : ∀ z : E × ℝ, u z =
      (v (spatial R x p z.1 z.2, R * z.2) - v (x, R)) / R -
        inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1))
    (z : E × ℝ) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hpbd : BddAbove (Set.range fun y : E => u (y, z.2 + ℓ) - ‖y - z.1‖ ^ 2 / (2 * ℓ)))
    (hmbd : BddBelow (Set.range fun y : E => u (y, z.2 - ℓ) + ‖y - z.1‖ ^ 2 / (2 * ℓ)))
    (hcbd : BddAbove (baryValues u ℓ z)) :
    (P (R * ℓ) v (spatial R x p z.1 z.2, R * z.2) =
      R * P ℓ u z + (v (spatial R x p z.1 z.2, R * z.2) - R * u z + R * a * ℓ)) ∧
    (M (R * ℓ) v (spatial R x p z.1 z.2, R * z.2) =
      R * M ℓ u z + (v (spatial R x p z.1 z.2, R * z.2) - R * u z - R * a * ℓ)) ∧
    (C (R * ℓ) v (spatial R x p z.1 z.2, R * z.2) =
      R * C ℓ u z + (v (spatial R x p z.1 z.2, R * z.2) - R * u z)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [hP]
    exact sSup_range_affine _ _ (fun y => spatial R x p y (z.2 + ℓ))
      (spatial_surjective R x p (z.2 + ℓ) hR.ne') R _ hR
      (forward_objective v u R x p a hR hfit z ℓ hℓ) hpbd
  · simp only [hM]
    exact sInf_range_affine _ _ (fun y => spatial R x p y (z.2 - ℓ))
      (spatial_surjective R x p (z.2 - ℓ) hR.ne') R _ hR
      (backward_objective v u R x p a hR hfit z ℓ hℓ) hmbd
  · simp only [hC]
    rw [baryValues_affine v u R x p a hR hfit z ℓ hℓ]
    exact sSup_affine_image _ R _ hR (baryValues_nonempty u ℓ z) hcbd

end Submission.Obl.iharm_fitted_envelope_covariance
