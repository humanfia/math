-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/DualRate.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.Config
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DualParameters
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ControlledFamily

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DualRate

open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal (IncidenceBound)

/-- A positive finest surplus supplies a raised dual point dimension
throughout the actual dual core. The target-to-dual-fibre gap needs no
additional lower bound. -/
theorem exists_raised_rate {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hs : κ ≤ s) (hγs : γ ≤ s / 2)
    (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hσlo : κ ≤ d - ((d + s) / 2 - γ))
    (hσhi : d - ((d + s) / 2 - γ) ≤ 1 - κ)
    (hθ : 0 < θ) (hR : CoreR κ γ) :
    ∃ β u b : ℝ, 0 ≤ β ∧ β < u ∧ u ≤ 2 ∧
      u < (s + θ) + ((d + s) / 2 - γ) ∧
      (d + s) / 2 - γ < b ∧
      IncidenceBound (d - ((d + s) / 2 - γ)) β b := by
  obtain ⟨v, hv, hboost⟩ := DualParameters.core_boost hs hγs hd hσlo hσhi
  let w := min (v / 2) (θ / 4)
  have hw : 0 < w := lt_min (by positivity) (by positivity)
  have hwv : w ≤ v / 2 := min_le_left _ _
  have hwθ : w ≤ θ / 4 := min_le_right _ _
  obtain ⟨hlo, hhi, hleft, hright, heq⟩ := hboost w hw.le (by linarith)
  let β := s + ((d + s) / 2 - γ) + w
  let u := β + w
  let b := ((d + s) / 2 - γ) + w / 2
  have hbase : Inc (d - ((d + s) / 2 - γ)) β b := by
    dsimp only [b]
    rw [← heq]
    exact hR _ _ hlo hhi hleft hright.le
  have hσ : 0 < d - ((d + s) / 2 - γ) := hκ.trans_le hσlo
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hu2 : u ≤ 2 := by
    dsimp [u, β]
    have hvbound := hboost v hv.le le_rfl
    linarith [hvbound.2.2.2.1]
  refine ⟨β, u, b, hβ, by dsimp [u]; linarith, hu2,
    by dsimp [u, β]; linarith, by dsimp [b]; linarith, ?_⟩
  exact Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.incidenceBound_of_rfrozen
    hbase

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DualRate
