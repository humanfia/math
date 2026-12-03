import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_fitted_envelope_covariance.Covariance
import Submission.Obl.iharm_fitted_envelope_covariance.Growth
set_option linter.unusedVariables false

/-!
# `Submission.iharm_fitted_envelope_covariance`

Positive fitted changes of frame rescale the three envelope objectives. The growth
bound makes their extrema finite, so the objective identities pass to the envelopes.
-/

theorem Submission.iharm_fitted_envelope_covariance : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → ∀ (v u : E × ℝ → ℝ) (G R : ℝ) (x p : E) (a : ℝ), 0 < G → 0 < R → Continuous u → (∀ (K : ℝ), 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K → |u (y, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (∀ z : E × ℝ, u z = (v (x + R • z.1 + (R * (z.2 - 1)) • p, R * z.2) - v (x, R)) / R - inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1)) → ∀ (z : E × ℝ) (ℓ : ℝ), 0 < ℓ → ((P ℓ u z - u z) / ℓ = (P (R * ℓ) v (x + R • z.1 + (R * (z.2 - 1)) • p, R * z.2) - v (x + R • z.1 + (R * (z.2 - 1)) • p, R * z.2)) / (R * ℓ) - a) ∧ ((u z - M ℓ u z) / ℓ = (v (x + R • z.1 + (R * (z.2 - 1)) • p, R * z.2) - M (R * ℓ) v (x + R • z.1 + (R * (z.2 - 1)) • p, R * z.2)) / (R * ℓ) - a) ∧ (C ℓ u z - u z = (C (R * ℓ) v (x + R • z.1 + (R * (z.2 - 1)) • p, R * z.2) - v (x + R • z.1 + (R * (z.2 - 1)) • p, R * z.2)) / R) := by
  intro E _ _ _ P M C hP hM hC v u G R x p a hG hR hu hgrowth hfit z ℓ hℓ
  have hpbd := Submission.Obl.iharm_fitted_envelope_covariance.bddAbove_P_obj
    u G hgrowth (z.2 + ℓ) z.1 ℓ hℓ
  have hmbd := Submission.Obl.iharm_fitted_envelope_covariance.bddBelow_M_obj
    u G hgrowth (z.2 - ℓ) z.1 ℓ hℓ
  have hcbd := Submission.Obl.iharm_fitted_envelope_covariance.bddAbove_C_obj
    u G hgrowth z.2 z.1 ℓ hℓ
  obtain ⟨hp, hm, hc⟩ :=
    Submission.Obl.iharm_fitted_envelope_covariance.envelope_values_of_bounded
      P M C hP hM hC v u R x p a hR hfit z ℓ hℓ hpbd hmbd hcbd
  dsimp only [Submission.Obl.iharm_fitted_envelope_covariance.spatial] at hp hm hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hp]
    field_simp [hR.ne', hℓ.ne']
    ring
  · rw [hm]
    field_simp [hR.ne', hℓ.ne']
    ring
  · rw [hc]
    field_simp [hR.ne']
    ring
