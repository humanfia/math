import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.HighFloorTests
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.HighFloorRetained
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.HighFloorBoundary
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.ForcedStart
import Submission.Obl.br3_forced_root_gap_rate_improvement.TimeFloor

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators

/-- Uniform early forced tests follow from the actual high-output cut.
The fixed unit duration makes the output-floor tolerance independent of
the analytic class chosen by the saturation witnesses. -/
theorem uniform_early_forced_saturation_high_floor {γ β : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hβ : γ / 2 < β)
    (hG : PacketGrowth γ β) (hC : CompositionRelHighFloorContract γ)
    (hforced : ForcedSaturation γ β) :
    ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ κ ≤ 3 ∧
      ∀ r : ℝ, 0 < r → r < 1 → ∀ η : ℝ, 0 < η →
        ∃ B : ClassBounds, B.Valid ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
          T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = r ∧
          T.rootBound = PacketSystem.rootLevel T.system γ ∧
          T.deficit γ β ≤ η ∧ PacketSystem.RootGap T.system γ α κ := by
  have hβpos : 0 < β := by linarith
  obtain ⟨α, κ₀, hα, hκ₀, hwitnesses⟩ :=
    (forcedSaturation_iff_finite_witnesses γ β).mp hforced
  let κ := min κ₀ 3
  have hκ : 0 < κ := lt_min hκ₀ (by norm_num)
  have hκle : κ ≤ κ₀ := min_le_left _ _
  refine ⟨α, κ, hα, hκ, min_le_right _ _, ?_⟩
  intro r hr hr1 η hη
  let δ := min (η / 100) (β / 100)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδη : δ ≤ η / 100 := min_le_left _ _
  have hδβ : δ ≤ β / 100 := min_le_right _ _
  obtain ⟨B, hB, htests⟩ := hwitnesses δ hδ
  let B₁ := ClassBounds.atTimeFloor B 1
  have hB₁ : B₁.Valid := ClassBounds.valid_atTimeFloor hB (by norm_num)
  obtain ⟨εF, hεF, hfloor⟩ := ScoreTest.exists_high_floor_test hB₁ hγ.le hγ1 hβpos.le hG hδ
    (by change 8 * δ ≤ β * 1; linarith)
  obtain ⟨Bₑ, hBₑ, εcut, hεcut, hcut⟩ := retained_step_of_high_floor_composition hG hC hB₁
    (floorPower := 4 * B₁.Hhi + 2)
    (show 0 < 1 - r by linarith) hr (show 0 < η / 100 by positivity)
  refine ⟨Bₑ, hBₑ, ?_⟩
  intro ε₀ hε₀
  obtain ⟨Tin, hTin, hεin, ht, hcan, hdef, hgap⟩ :=
    htests (min εF (min εcut ε₀)) (lt_min hεF (lt_min hεcut hε₀))
  have hTin₁ : Tin.Valid B₁ γ :=
    ⟨PacketSystem.inClass_atTimeFloor hTin.1 (by rw [ht]), hTin.2⟩
  obtain ⟨U, hU, hsameU, htU, hKU, hdefU, hfloorU⟩ := hfloor Tin hTin₁
    (hεin.trans_le (min_le_left _ _)) hdef
  have hεU : U.system.ε < min εcut ε₀ := by
    rw [PacketSystem.ε_of_sameInput hsameU]
    exact hεin.trans_le (min_le_right _ _)
  obtain ⟨Tout, hTout, hsame, htout, hKout, hdefout⟩ := hcut U hU
    (hεU.trans_le (min_le_left _ _)) (by rw [htU, ht]; linarith) hfloorU
  have hHP : 0 ≤ Tin.system.HP :=
    (PacketSystem.t_pos_of_inClass hB hTin.1).le.trans hTin.1.2.2.2.2.2.2.1
  have hraw := PacketSystem.rootGap_of_wideLevel_gap hγ.le hα.le hHP
    (PacketSystem.ℓ_pos_of_inClass hTin.1) (hκle.trans hgap)
  refine ⟨Tout, hTout, ?_, ?_, ?_, ?_,
    PacketSystem.rootGap_of_sameInput hsame (PacketSystem.rootGap_of_sameInput hsameU hraw)⟩
  · rw [PacketSystem.ε_of_sameInput hsame]
    exact hεU.trans_le (min_le_right _ _)
  · rw [htout, htU, ht]
    ring
  · rw [hKout, hKU, PacketSystem.rootLevel_of_sameInput hsame γ,
      PacketSystem.rootLevel_of_sameInput hsameU γ]
    exact hcan
  · linarith


/-- The early tests may themselves be chosen with the actual output
floor. Reassigning the duration floor to the fixed time avoids any
circular dependence between the accuracy and the analytic class. -/
theorem uniform_early_forced_high_floor_tests {γ β : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hβ : γ / 2 < β)
    (hG : PacketGrowth γ β) (hC : CompositionRelHighFloorContract γ)
    (hforced : ForcedSaturation γ β) :
    ∃ α κ : ℝ, 0 < α ∧ 0 < κ ∧ κ ≤ 3 ∧
      ∀ r : ℝ, 0 < r → r < 1 → ∀ η : ℝ, 0 < η →
        ∃ B : ClassBounds, B.Valid ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ∃ T : ScoreTest,
          T.Valid B γ ∧ T.system.ε < ε₀ ∧ T.system.t = r ∧
          T.rootBound = PacketSystem.rootLevel T.system γ ∧
          T.deficit γ β ≤ η ∧ PacketSystem.RootGap T.system γ α κ ∧ T.HasPhysicalFloor B := by
  have hβpos : 0 < β := by linarith
  obtain ⟨α, κ, hα, hκ, hκ3, htimes⟩ :=
    uniform_early_forced_saturation_high_floor hγ hγ1 hβ hG hC hforced
  refine ⟨α, κ, hα, hκ, hκ3, ?_⟩
  intro r hr hr1 η hη
  let δ := min (η / 8) (β * r / 100)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδη : δ ≤ η / 8 := min_le_left _ _
  have hδβ : δ ≤ β * r / 100 := min_le_right _ _
  obtain ⟨B, hB, htests⟩ := htimes r hr hr1 δ hδ
  let B₁ := ClassBounds.atTimeFloor B r
  have hB₁ : B₁.Valid := ClassBounds.valid_atTimeFloor hB hr
  obtain ⟨εF, hεF, hfloor⟩ := ScoreTest.exists_high_floor_test hB₁ hγ.le hγ1 hβpos.le hG hδ
    (by change 8 * δ ≤ β * r; linarith)
  refine ⟨B₁, hB₁, ?_⟩
  intro ε₀ hε₀
  obtain ⟨T, hT, hε, ht, hcan, hdef, hgap⟩ := htests (min εF ε₀) (lt_min hεF hε₀)
  have hT₁ : T.Valid B₁ γ :=
    ⟨PacketSystem.inClass_atTimeFloor hT.1 (by rw [ht]), hT.2⟩
  obtain ⟨U, hU, hsame, htU, hKU, hdefU, hfloorU⟩ :=
    hfloor T hT₁ (hε.trans_le (min_le_left _ _)) hdef
  refine ⟨U, hU, ?_, htU.trans ht, ?_, ?_,
    PacketSystem.rootGap_of_sameInput hsame hgap, hfloorU⟩
  · rw [PacketSystem.ε_of_sameInput hsame]
    exact hε.trans_le (min_le_right _ _)
  · rw [hKU, PacketSystem.rootLevel_of_sameInput hsame γ]
    exact hcan
  · linarith

-- The schedule proof below adapts the owned Global/ForcedStart.lean,
-- originally this LOT tree, o139, x0595, commit 6d23a5f.
/-- For every finite chain length, fix its positive step before all
accuracy and precision choices. Actual early forced tests then give the
elongated boundary event at least half of their current probability.
Only the positive-time composition contract is used. -/
theorem exists_forced_boundary_start_high_floor {γ β : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ : γ / 2 < β) (hG : PacketGrowth γ β) (hC : CompositionRelHighFloorContract γ)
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
  obtain ⟨α, κ, hα, hκ, hκ3, htimes⟩ := uniform_early_forced_high_floor_tests hγ hγ1 hβ hG hC hforced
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
  obtain ⟨δ, hδ, hclasses⟩ := forced_elongated_event_early_high_floor hγ.le hγ1 hβ hG hC
    hh hrmin hh hκ hκ3 hα
  refine ⟨r, h, hr, hrα, hr4, hh, hhα₀, hMh.trans (by linarith), ?_, ?_⟩
  · intro i hi
    obtain ⟨hfirst, hsecond, hthird⟩ := hschedule i hi
    exact ⟨hfirst, hsecond.trans hα'le, hthird⟩
  · intro η hη
    obtain ⟨B, hB, htests⟩ := htimes r hr (by linarith) (min η δ) (lt_min hη hδ)
    obtain ⟨εcut, hεcut, hboundary⟩ := hclasses B hB (4 * B.Hhi + 2)
    refine ⟨B, hB, ?_⟩
    intro ε₀ hε₀
    obtain ⟨T, hT, hε, ht, hcan, hdef, hgap, hfloor⟩ :=
      htests (min εcut ε₀) (lt_min hεcut hε₀)
    refine ⟨T, hT, hε.trans_le (min_le_right _ _), ht, hcan,
      hdef.trans (min_le_left _ _), hgap, ?_⟩
    have hbound := hboundary T hT (hε.trans_le (min_le_left _ _)) hfloor
      (by rw [ht]; dsimp [rmin]; linarith) (by rw [ht]; exact hrα.le)
      hsmall hcan hgap (hdef.trans (min_le_right _ _))
    convert hbound using 1 <;> ring


end Submission.Obl.br3_forced_root_gap_rate_improvement
