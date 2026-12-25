import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_barycentric_regular
import Submission.Obl.iharm_contact_initial_slopes.Assembly
import Submission.Obl.iharm_contact_initial_slopes.CommonLimits
import Submission.Obl.iharm_contact_initial_slopes.SlopeOrder
set_option linter.unusedVariables false

/-!
# `Submission.iharm_contact_initial_slopes`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_contact_initial_slopes`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_contact_initial_slopes/`
belong to this obligation.
-/

theorem Submission.iharm_contact_initial_slopes : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → ∀ (κ : ℝ) (v W : E × ℝ → ℝ), 0 < κ → Continuous v → (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) → (∃ G : ℝ, 0 < G ∧ ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (∀ (t : ℝ) (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) → Finset.univ.sum θ = 1 → Finset.univ.sum (fun i => θ i * v (y i, t)) - v (Finset.univ.sum (fun i => θ i • y i), t) ≤ κ * Real.sqrt (Finset.univ.sum (fun i => θ i * ‖y i - Finset.univ.sum (fun j => θ j • y j)‖ ^ 2))) → C 1 v (0, 1) - v (0, 1) = κ ^ 2 / 2 → ContinuousOn W {z : E × ℝ | 0 < z.2} → (∀ z : E × ℝ, 0 < z.2 → W z = C z.2 v z - κ ^ 2 * z.2 / 2) → (∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = W z → (∀ᶠ w in nhds z, W w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) → ∃ H : ℝ, Filter.Tendsto (fun r : ℝ => (P r v (0, 1) - v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (v (0, 1) - M r v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (P r W (0, 1) - W (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) := by
  intro E _ _ _
  exact Submission.Obl.iharm_contact_initial_slopes.main_of_api E
    Submission.Obl.iharm_contact_initial_slopes.forwardSlopeMono
    Submission.Obl.iharm_contact_initial_slopes.backwardLowerForwardLower
    (Submission.Obl.iharm_contact_initial_slopes.commonLimits_of_api
      Submission.Obl.iharm_contact_initial_slopes.forwardSlopeMono
      Submission.Obl.iharm_contact_initial_slopes.backwardLowerForwardLower)
