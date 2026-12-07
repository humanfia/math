import Submission.Obl.k4_scalar_graph_residual_discovery.DiscoveryBudget
import Submission.Obl.k4_scalar_graph_residual_discovery.DiscoveryGrowth
import Submission.Obl.k4_scalar_graph_residual_discovery.OriginalPowerFloors

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_graph_residual_discovery

open Filter
open scoped ENNReal
open Submission.Obl.k4_scalar_marked_coefficient_smoothing

/-- The literal original-state row selection factor is the extended-real
image of its polynomial real bound. -/
theorem discoveryFirstFactor_eq_ofReal (Hg : ℝ) (C J : ℕ) :
    discoveryFirstFactor Hg C J =
      ENNReal.ofReal (((4 : ℝ) ^ 3 * (8 * (⌈(2 * Hg + 2) ^ 2⌉₊ : ℝ))) ^ (C * J + 1)) := by
  unfold discoveryFirstFactor
  simp (disch := positivity) only [ENNReal.ofReal_pow, ENNReal.ofReal_mul,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  norm_num

/-- The actual first common-choice cost leaves a fixed power mass floor
in every sufficiently late original residual. -/
theorem eventually_discovery_first_source_floor {N Hg : ℕ → ℝ}
    (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop) (hHg : Subpower N Hg)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (C J : ℕ) :
    ∀ᶠ k in atTop,
      ENNReal.ofReal (2 * N k ^ (-σ)) * discoveryFirstFactor (Hg k) C J ≤
        ENNReal.ofReal (δ / (2 * Hg k)) := by
  have hF := DiscoveryGrowth.subpower_first_row_factor hN hNt hHg (C * J + 1)
  filter_upwards [eventually_original_source_power_floor hN hNt hHg hF hδ hσ] with k hk
  simpa only [discoveryFirstFactor_eq_ofReal] using hk

end Submission.Obl.k4_scalar_graph_residual_discovery
