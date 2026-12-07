-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/PredictedTransversality.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.TransverseCaps

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

namespace PacketSystem

/-- The literal source-intersection count for a misaligned winning cap
and a predicted endpoint normal. Both strip constants and prediction
constants are fixed before precision; every finite source array and
orientation/center table comes afterward. -/
theorem exists_predicted_transverse_root_count_precision {h η Cstrip Cpredict : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hstrip : 0 < Cstrip) (hpredict : 0 ≤ Cpredict) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, 0 < S.ε → S.ε < min ε₀ 1 →
      ∀ γ g e : ℝ, 0 ≤ e - 2 * h - η → e - 2 * h - η ≤ S.HP / 2 →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((activeRootCap S U z w (e - 2 * h - η) (e - 2 * h - η)).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ (e - 2 * h - η) (e - 2 * h - η))) →
      ∀ (assigned actual predict zvD zvE zxD zxE : ℂ),
        ‖assigned‖ = 1 → ‖actual‖ = 1 → ‖predict‖ = 1 →
        S.ε ^ h ≤ |(assigned / predict).im| →
        |(actual / predict).im| ≤ Cpredict * S.ε ^ (4 * h) →
        ((transverseRootSources S e Cstrip actual assigned zvD zvE zxD zxE).card : ℝ) ≤
          (1 / S.ε) ^ (g - 2 * e + 4 * h + 2 * η) := by
  obtain ⟨εA, hεA, hangle⟩ := Submission.Lib.BR3RootAlignment.Cut.exists_predicted_angle_precision hh hpredict
  obtain ⟨εI, hεI, hintersection⟩ := exists_transverse_root_count_precision hη hstrip
  refine ⟨min εA εI, lt_min hεA hεI, ?_⟩
  intro S hε hsmall γ g e hdepth hHP hcounts assigned actual predict zvD zvE zxD zxE
    ha hb hc hfar hclose
  have heA : S.ε < min εA 1 := lt_min
    (hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hsmall.trans_le (min_le_right _ _))
  have heI : S.ε < min εI 1 := lt_min
    (hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (hsmall.trans_le (min_le_right _ _))
  have hsep := hangle S.ε hε heA assigned actual predict ha hb hc hfar hclose
  have hcount := hintersection S hε heI γ g e (2 * h) (by linarith) hdepth hHP hcounts
    actual assigned zvD zvE zxD zxE hb ha hsep
  convert hcount using 1 <;> ring

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
