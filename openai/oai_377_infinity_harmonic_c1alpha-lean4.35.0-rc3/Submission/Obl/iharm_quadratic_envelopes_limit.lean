import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_quadratic_envelopes_limit.Convergence

theorem Submission.iharm_quadratic_envelopes_limit : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → ∀ (g : ℕ → E × ℝ → ℝ) (f : E × ℝ → ℝ) (G : ℝ), 0 < G → (∀ n, Continuous (g n)) → Continuous f → (∀ n, (∀ (K : ℝ), 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K → |(g n) (y, t)| ≤ G * K * (1 + Real.log K) ^ 2)) → (∀ (K : ℝ), 2 ≤ K → ∀ (y : E) (t : ℝ), ‖y‖ ≤ K → |t| ≤ K → |f (y, t)| ≤ G * K * (1 + Real.log K) ^ 2) → TendstoLocallyUniformly g f Filter.atTop → ∀ (z : ℕ → E) (z₀ : E), Filter.Tendsto z Filter.atTop (nhds z₀) → Filter.Tendsto (fun n => g n (z n, 0)) Filter.atTop (nhds (f (z₀, 0))) ∧ ∀ (ℓ : ℝ), 0 < ℓ → Filter.Tendsto (fun n => P ℓ (g n) (z n, 0)) Filter.atTop (nhds (P ℓ f (z₀, 0))) ∧ Filter.Tendsto (fun n => M ℓ (g n) (z n, 0)) Filter.atTop (nhds (M ℓ f (z₀, 0))) := by
  intro E _ _ _ P M hP hM g f G hG hc hc0 hg hg0 hlim z z₀ hz
  exact Submission.Obl.iharm_quadratic_envelopes_limit.quadratic_envelopes_limit
    P M hP hM g f G hG hc hc0 hg hg0 hlim z z₀ hz
