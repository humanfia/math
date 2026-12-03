/-
Adapted from this LOT tree, obligation o139, session x0595, branch x0595 at
6d23a5f, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Global/ForcedStart.lean
(the session's own notes there credit x0504/x0506/x0476 for inherited parts).
Only the namespace and the module paths were changed (Systems/Interface -> Model).
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.EarlyForced
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.EarlyBoundary
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Schedule
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.ForcedComposition

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- The root window and gap are fixed before every choice of early time,
accuracy and analytic class. The harmless upper bound on the gap permits
the low-mass norm estimate to be used without further choices. -/
theorem uniform_early_forced_saturation {γ β : ℝ} (hγ : 0 ≤ γ)
    (hG : PacketGrowth γ β) (hC : CompositionRelForcedContract γ)
    (hforced : ForcedSaturation γ β) :
    ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ κ ≤ 3 ∧
      ∀ r : ℝ, 0 < r → r < 1 → ∀ η : ℝ, 0 < η →
        ∃ B : ClassBounds, B.Valid ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
          T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = r ∧
          T.rootBound = PacketSystem.rootLevel T.system γ ∧
          T.deficit γ β ≤ η ∧ PacketSystem.RootGap T.system γ α κ := by
  obtain ⟨α, κ₀, hα, hκ₀, hwitnesses⟩ :=
    (forcedSaturation_iff_finite_witnesses γ β).mp hforced
  let κ := min κ₀ 3
  have hκ : 0 < κ := lt_min hκ₀ (by norm_num)
  have hκle : κ ≤ κ₀ := min_le_left _ _
  refine ⟨α, κ, hα, hκ, min_le_right _ _, ?_⟩
  intro r hr hr1 η hη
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
    (PacketSystem.ℓ_pos_of_inClass hTin.1) (hκle.trans hgap)
  refine ⟨Tout, hTout, ?_, ?_, ?_, ?_, PacketSystem.rootGap_of_sameInput hsame hraw⟩
  · rw [PacketSystem.ε_of_sameInput hsame]
    exact hεin.trans_le (min_le_right _ _)
  · rw [htout, ht]
    ring
  · rw [hKout, PacketSystem.rootLevel_of_sameInput hsame γ]
    exact hcan
  · linarith

/-- For every finite chain length, fix its positive step before all
accuracy and precision choices. Actual early forced tests then give the
elongated boundary event at least half of their current probability.
Only the positive-time composition contract is used. -/
theorem exists_forced_boundary_start {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : γ / 2 < β) (hG : PacketGrowth γ β) (hC : CompositionRelForcedContract γ)
    (hforced : ForcedSaturation γ β) :
    ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ κ ≤ 3 ∧
      ∀ (q : ℕ) (M : ℝ), 0 ≤ M →
        ∃ r h : ℝ, 0 < r ∧ r < min α (κ / 4) ∧ r < 1 / 4 ∧
          0 < h ∧ h ≤ α / 16 ∧ M * h / γ ≤ α / 4 ∧
          (∀ i : ℕ, i ≤ q → 2 * h < r - 2 * (i : ℝ) * h ∧
            r - 2 * (i : ℝ) * h ≤ α ∧
            h < (1 - (r - 2 * (i : ℝ) * h)) / 2) ∧
          ∀ η : ℝ, 0 < η →
            ∃ B : ClassBounds, B.Valid ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
              T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = r ∧
              T.rootBound = PacketSystem.rootLevel T.system γ ∧
              T.deficit γ β ≤ η ∧ PacketSystem.RootGap T.system γ α κ ∧
              (1 / 2 : ℝ) ≤ T.eventProb (fun _ j =>
                (T.system.HP - T.system.t) / 2 - 2 * h ≤ (T.aperture j).a ∧
                (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
                α / 4 ≤ (T.aperture j).a - (T.aperture j).b) := by
  classical
  obtain ⟨α, κ, hα, hκ, hκ3, htimes⟩ := uniform_early_forced_saturation hγ.le hG hC hforced
  refine ⟨α, κ, hα, hκ, hκ3, ?_⟩
  intro q M hM
  let α' := min α (κ / 4)
  have hα' : 0 < α' := lt_min hα (by positivity)
  have hα'le : α' ≤ α := min_le_left _ _
  obtain ⟨r, h, hr, hrα, hr4, hh, hhα, hMh, hschedule⟩ :=
    exists_forced_backward_schedule q hα' hγ hM
  have hhα₀ : h ≤ α / 16 := hhα.trans (div_le_div_of_nonneg_right hα'le (by norm_num))
  have hsmall : h + h ≤ α / 4 := by linarith
  have hr2h : 2 * h < r := by simpa using (hschedule 0 (by omega)).1
  let rmin := (r - 2 * h) / 2
  have hrmin : 0 < rmin := by dsimp [rmin]; linarith
  obtain ⟨δ, hδ, hclasses⟩ := forced_elongated_event_early hγ.le hγ1 hβ hG hC
    hh hrmin hh hκ hκ3 hα
  refine ⟨r, h, hr, hrα, hr4, hh, hhα₀, hMh.trans (by linarith), ?_, ?_⟩
  · intro i hi
    obtain ⟨hfirst, hsecond, hthird⟩ := hschedule i hi
    exact ⟨hfirst, hsecond.trans hα'le, hthird⟩
  · intro η hη
    obtain ⟨B, hB, htests⟩ := htimes r hr (by linarith) (min η δ) (lt_min hη hδ)
    obtain ⟨εcut, hεcut, hboundary⟩ := hclasses B hB
    refine ⟨B, hB, ?_⟩
    intro ε₀ hε₀
    obtain ⟨T, hT, hε, ht, hcan, hdef, hgap⟩ :=
      htests (min εcut ε₀) (lt_min hεcut hε₀)
    refine ⟨T, hT, hε.trans_le (min_le_right _ _), ht, hcan,
      hdef.trans (min_le_left _ _), hgap, ?_⟩
    have hbound := hboundary T hT (hε.trans_le (min_le_left _ _))
      (by rw [ht]; dsimp [rmin]; linarith) (by rw [ht]; exact hrα.le)
      hsmall hcan hgap (hdef.trans (min_le_right _ _))
    convert hbound using 1 <;> ring

end Submission.Obl.br3_forced_root_gap_rate_improvement
