-- Adapted from this LOT tree, obligation o139, session x0506, commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/EarlyForced.lean
-- Earlier provenance is retained below. The accepted o110 model is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.RetainedStep
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.RootGapBridge
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.ForcedComposition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- A forced duration-one family can be observed at any fixed earlier
positive duration. Its window and gap are unchanged, and every prescribed
accuracy still has one fixed analytic class at all small precisions. -/
theorem early_forced_saturation {γ β r : ℝ} (hγ : 0 ≤ γ)
    (hG : PacketGrowth γ β) (hC : CompositionRelForcedContract γ)
    (hforced : ForcedSaturation γ β) (hr : 0 < r) (hr1 : r < 1) :
    ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ ∀ η : ℝ, 0 < η →
      ∃ B : ClassBounds, B.Valid ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
        T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = r ∧
        T.rootBound = PacketSystem.rootLevel T.system γ ∧
        T.deficit γ β ≤ η ∧ PacketSystem.RootGap T.system γ α κ := by
  obtain ⟨α, κ, hα, hκ, hwitnesses⟩ :=
    (forcedSaturation_iff_finite_witnesses γ β).mp hforced
  refine ⟨α, κ, hα, hκ, ?_⟩
  intro η hη
  obtain ⟨B, hB, htests⟩ := hwitnesses (η / 3) (by positivity)
  obtain ⟨Bₑ, hBₑ, -, εcut, hεcut, hcut⟩ := retained_step_of_composition hG hC hB
    (show 0 < 1 - r by linarith) hr (show 0 < η / 13 by positivity)
  refine ⟨Bₑ, hBₑ, ?_⟩
  intro ε₀ hε₀
  obtain ⟨Tin, hTin, hεin, ht, hcan, hdef, hgap⟩ :=
    htests (min εcut ε₀) (lt_min hεcut hε₀)
  obtain ⟨Tout, hTout, hsame, htout, hKout, hdefout⟩ := hcut Tin hTin
    (hεin.trans_le (min_le_left _ _)) (by rw [ht]; linarith)
  have hHP : 0 ≤ Tin.system.HP :=
    (PacketSystem.t_pos_of_inClass hB hTin.1).le.trans hTin.1.2.2.2.2.2.2.1
  have hraw := PacketSystem.rootGap_of_wideLevel_gap hγ hα.le hHP
    (PacketSystem.ℓ_pos_of_inClass hTin.1) hgap
  refine ⟨Tout, hTout, ?_, ?_, ?_, ?_, PacketSystem.rootGap_of_sameInput hsame hraw⟩
  · rw [PacketSystem.ε_of_sameInput hsame]
    exact hεin.trans_le (min_le_right _ _)
  · rw [htout, ht]
    ring
  · rw [hKout, PacketSystem.rootLevel_of_sameInput hsame γ]
    exact hcan
  · linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
