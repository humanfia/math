import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_sheared_fit_compactness.Assemble
import Submission.Obl.iharm_sheared_fit_compactness.FitBounds
set_option linter.unusedVariables false

/-!
# `Submission.iharm_sheared_fit_compactness`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_sheared_fit_compactness`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_sheared_fit_compactness/`
belong to this obligation.
-/

theorem Submission.iharm_sheared_fit_compactness : ∀ (m : ℕ), ∀ (v : ℕ → (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ), (∀ i : ℕ, v i (0, 0) = 0) → (∀ K : ℝ, 0 < K → ∀ᶠ i in Filter.atTop, ContinuousOn (v i) (Metric.closedBall (0 : (EuclideanSpace ℝ (Fin m)) × ℝ) K)) → (∀ (K S : ℝ), 1 ≤ K → 0 < S → ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in Filter.atTop, ∀ (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → ∃ (p : (EuclideanSpace ℝ (Fin m))) (q : ℝ), ‖p‖ + |q| ≤ B ∧ ∀ (h : (EuclideanSpace ℝ (Fin m))) (ℓ : ℝ), |ℓ| ≤ S → ‖h - ℓ • p‖ ≤ S → |v i (x + h, t + ℓ) - v i (x, t) - inner ℝ p h - q * ℓ| ≤ 128 * S) → ∃ (s : ℕ → ℕ) (g : (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ), StrictMono s ∧ TendstoLocallyUniformly (fun i => v (s i)) g Filter.atTop ∧ Continuous g ∧ g (0, 0) = 0 ∧ (∀ (x : (EuclideanSpace ℝ (Fin m))) (t R : ℝ), 0 < R → ∃ (p : (EuclideanSpace ℝ (Fin m))) (a : ℝ), ∀ (h : (EuclideanSpace ℝ (Fin m))) (ℓ : ℝ), |ℓ| ≤ R → ‖h - ℓ • p‖ ≤ R → |g (x + h, t + ℓ) - g (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ 256 * R) := by
  intro m v h0 hc hfit
  apply Submission.Obl.iharm_sheared_fit_compactness.compactness_of_estimates v h0 hc hfit
  · intro z ε hε
    obtain ⟨δ, hδ, hmod⟩ :=
      Submission.Obl.iharm_sheared_fit_compactness.eventually_dist_lt_of_fits v hfit z ε hε
    refine ⟨δ, hδ, ?_⟩
    exact hmod.mono fun i hi y hy => (dist_comm _ _).trans_lt (hi y hy)
  · exact Submission.Obl.iharm_sheared_fit_compactness.eventually_abs_le_of_fits v h0 hfit
