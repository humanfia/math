-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/CoreAndEndpoint.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreGain
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.UpperEdge

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore

/-- Combining the direct core argument with endpoint transfer leaves
only dual fibre dimensions strictly below the original core. -/
theorem chosenGain_when_dual_ge_core {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hγs : γ ≤ s / 2) (hσlo : κ ≤ d - ((d + s) / 2 - γ))
    (hθ : 0 < θ) (hR : CoreR κ γ) (hE : EndpointFamily) : ChosenGain s d γ θ := by
  by_cases hσhi : d - ((d + s) / 2 - γ) ≤ 1 - κ
  · exact chosenGain_on_dual_core hκ hγ hs hs1 hsd hd hgap hγs hσlo hσhi hθ hR
  · obtain ⟨e, η, D, c, he, hη, hD, hc, hbound⟩ :=
      UpperEdge.fixed_gain hκ hs hs1 hd (lt_of_not_ge hσhi)
        (hE s (by linarith) (by linarith))
    refine ⟨θ, e, η, hθ, le_rfl, he, hη, ?_⟩
    intro N _
    refine ⟨D, c, hD, hc, ?_⟩
    intro ρ hρ hρD hρ1 n _ _ q _ P m T hcfg hPcap _ _ _ _ _
    exact hbound ρ hρ hρD hρ1 P m T hcfg hPcap


end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore
