import Submission.Obl.iharm_constant_slope_comparison.Continuity

namespace Submission.Obl.iharm_constant_slope_comparison

lemma forward_continuity : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : E × ℝ → ℝ) (P : ℝ → E × ℝ → ℝ), Continuous v → (∃ G : ℝ, 0 < G ∧ ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (∀ (r : ℝ) (z : E × ℝ), P r z = sSup (Set.range fun y : E => v (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (x : E) (t : ℝ), ContinuousOn (fun r : ℝ => if r = 0 then v (x, t) else P r (x, t)) (Set.Ici 0)) := by
  intro E _ _ _ v P hc hg hP x t
  have hlog : HasLogGrowth v := hg
  simpa only [forwardEnvelope, hP, Prod.fst, Prod.snd] using
    forwardEnvelope_continuousOn hlog.quartic hc x t

end Submission.Obl.iharm_constant_slope_comparison
