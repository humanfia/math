import Submission.Obl.iharm_barycentric_limit.Growth
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology

namespace Submission.Obl.iharm_barycentric_limit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Local uniform convergence and the common tail bound preserve a quadratic majorant,
up to an arbitrarily small constant. -/
lemma eventually_quadratic_majorant (u : ℕ → E × ℝ → ℝ) (v : E × ℝ → ℝ)
    (G r : ℝ) (z : E × ℝ) (p : E) (b : ℝ) (hr : 0 < r)
    (hgrowth : ∀ n K, 2 ≤ K → ∀ x t, ‖x‖ ≤ K → |t| ≤ K →
      |u n (x, t)| ≤ G * K * (1 + Real.log K) ^ 2)
    (hlim : TendstoLocallyUniformly u v atTop)
    (hmajor : ∀ w, v (w, z.2) - ‖w‖ ^ 2 / (2 * r) - inner ℝ p (w - z.1) ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w, u n (w, z.2) - ‖w‖ ^ 2 / (2 * r) -
      inner ℝ p (w - z.1) ≤ b + ε := by
  have htail := log_growth_subquadratic G ‖p‖ (‖p‖ * ‖z.1‖ - b)
    (1 / (2 * r)) (by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.1 htail
  let S := max R (max 2 |z.2|)
  have hRS : R ≤ S := le_max_left _ _
  have h2S : 2 ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have htS : |z.2| ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  let K : Set (E × ℝ) := Metric.closedBall (0 : E) S ×ˢ {z.2}
  have hK : IsCompact K := (isCompact_closedBall (0 : E) S).prod isCompact_singleton
  have hunif : TendstoUniformlyOn u v atTop K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      hlim.tendstoLocallyUniformlyOn
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif ε hε] with n hn w
  by_cases hw : ‖w‖ ≤ S
  · have hwK : (w, z.2) ∈ K := by
      exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hw, rfl⟩
    have hdist := hn (w, z.2) hwK
    have hdiff : u n (w, z.2) - v (w, z.2) < ε := by
      simpa only [Real.dist_eq, abs_sub_comm] using
        (lt_of_le_of_lt (le_abs_self (u n (w, z.2) - v (w, z.2)))
          (by simpa only [Real.dist_eq, abs_sub_comm] using hdist))
    have := hmajor w
    linarith
  · have hSw : S ≤ ‖w‖ := le_of_lt (lt_of_not_ge hw)
    have hu := (le_abs_self (u n (w, z.2))).trans
      (hgrowth n ‖w‖ (h2S.trans hSw) w z.2 le_rfl (htS.trans hSw))
    have hpoly := hR ‖w‖ (hRS.trans hSw)
    have hi : -inner ℝ p (w - z.1) ≤ ‖p‖ * (‖w‖ + ‖z.1‖) := by
      calc
        _ ≤ |inner ℝ p (w - z.1)| := neg_le_abs _
        _ ≤ ‖p‖ * ‖w - z.1‖ := by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) p (w - z.1)
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sub_le w z.1) (norm_nonneg p)
    have htailbound : u n (w, z.2) - ‖w‖ ^ 2 / (2 * r) -
        inner ℝ p (w - z.1) ≤ b := by
      rw [div_eq_mul_inv] at *
      nlinarith [hu, hpoly, hi]
    exact htailbound.trans (le_add_of_nonneg_right hε.le)

end Submission.Obl.iharm_barycentric_limit
