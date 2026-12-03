import Submission.Obl.br3_forced_root_gap_rate_improvement.PhysicalFloorAt
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.HighFloorBoundary

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical

/-- The uncertainty-boundary estimate only needs the physical floor on
occupied rows. The exact restriction removes the unused rows and preserves
all event probabilities on the aperture labels. -/
theorem offBoundary_prob_small_uniform_output_floor {γ β : ℝ}
    (hβ : γ / 2 < β) (hG : PacketGrowth γ β)
    (hC : CompositionRelHighFloorContract γ) {h rmin μ ϑ : ℝ}
    (hh : 0 < h) (hrmin : 0 < rmin) (hμ : 0 < μ) (hϑ : 0 < ϑ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid → ∀ power : ℝ,
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      rmin ≤ T.system.t - 2 * h → T.HasOutputFloorAt power →
      T.deficit γ β ≤ δ →
      T.eventProb (fun _ j => (T.aperture j).a ≤
        (T.system.HP - T.system.t) / 2 - h - μ) ≤ ϑ := by
  obtain ⟨δ, hδ, H⟩ := offBoundary_prob_small_uniform_high_floor hβ hG hC hh hrmin hμ hϑ
  refine ⟨δ, hδ, ?_⟩
  intro B hB power
  obtain ⟨ε₀, hε₀, H₀⟩ := H B hB power
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε ht hfloor hdef
  have hv := ScoreTest.valid_restrictPhysicalFloorAt hT hfloor
  have hf := ScoreTest.hasPhysicalFloor_restrictPhysicalFloorAt T power
  have hd : (T.restrictPhysicalFloorAt power).deficit γ β ≤ δ := by
    rw [ScoreTest.deficit_restrictPhysicalFloorAt hT hfloor]
    exact hdef
  have hout := H₀ (T.restrictPhysicalFloorAt power) hv hε ht hf hd
  have hevent := ScoreTest.eventProb_restrictPhysicalFloorAt hT hfloor
    (fun _ j => (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 - h - μ)
  exact hevent.symm.trans_le hout

/-- The early elongated event on the original physical system and original
law. Only its sampled observations need the floor, so all incoming labels
can remain on the same full sample space. -/
theorem forced_elongated_event_early_output_floor {γ β : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : γ / 2 < β) (hG : PacketGrowth γ β)
    (hrel : CompositionRelHighFloorContract γ) {α κ h rmin μ : ℝ}
    (hh : 0 < h) (hrmin : 0 < rmin) (hμ : 0 < μ)
    (hκ : 0 < κ) (hκ3 : κ ≤ 3) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : ClassBounds, B.Valid → ∀ power : ℝ,
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
      T.Valid B γ → T.system.ε < ε₀ → T.HasOutputFloorAt power →
      rmin ≤ T.system.t - 2 * h → T.system.t ≤ min α (κ / 4) → h + μ ≤ α / 4 →
      T.rootBound = PacketSystem.rootLevel T.system γ →
      PacketSystem.RootGap T.system γ α κ → T.deficit γ β ≤ δ →
      (1 / 2 : ℝ) ≤ T.eventProb (fun _ j =>
        (T.system.HP - T.system.t) / 2 - h - μ ≤ (T.aperture j).a ∧
        (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
        α / 4 ≤ (T.aperture j).a - (T.aperture j).b) := by
  obtain ⟨δ, hδ, H⟩ := forced_elongated_event_early_high_floor hγ hγ1 hβ hG hrel
    hh hrmin hμ hκ hκ3 hα
  refine ⟨δ, hδ, ?_⟩
  intro B hB power
  obtain ⟨ε₀, hε₀, H₀⟩ := H B hB power
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε hfloor hr ht hsmall hcan hgap hdef
  have hv := ScoreTest.valid_restrictPhysicalFloorAt hT hfloor
  have hf := ScoreTest.hasPhysicalFloor_restrictPhysicalFloorAt T power
  have hd : (T.restrictPhysicalFloorAt power).deficit γ β ≤ δ := by
    rw [ScoreTest.deficit_restrictPhysicalFloorAt hT hfloor]
    exact hdef
  have hcan' : (T.restrictPhysicalFloorAt power).rootBound =
      PacketSystem.rootLevel (T.restrictPhysicalFloorAt power).system γ := by
    rw [PacketSystem.rootLevel_of_sameInput (ScoreTest.sameInput_restrictPhysicalFloorAt T power)]
    exact hcan
  have hgap' := PacketSystem.rootGap_of_sameInput
    (ScoreTest.sameInput_restrictPhysicalFloorAt T power) hgap
  have hout := H₀ (T.restrictPhysicalFloorAt power) hv hε hf hr ht hsmall hcan' hgap' hd
  have hevent := ScoreTest.eventProb_restrictPhysicalFloorAt hT hfloor (fun _ j =>
    (T.system.HP - T.system.t) / 2 - h - μ ≤ (T.aperture j).a ∧
    (T.aperture j).a ≤ (T.system.HP - T.system.t) / 2 ∧
    α / 4 ≤ (T.aperture j).a - (T.aperture j).b)
  exact hout.trans_eq hevent

end Submission.Obl.br3_forced_root_gap_rate_improvement
