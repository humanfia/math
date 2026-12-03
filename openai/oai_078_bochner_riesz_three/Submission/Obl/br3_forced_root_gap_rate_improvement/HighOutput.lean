-- Adapted from this LOT tree, obligation o150, session x0544, commit efa73002897fdee513320b451e3705ffa95f814b
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/HighOutput.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.OutputFloor
import Submission.Obl.br3_forced_root_gap_rate_improvement.Metrics

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketScore

namespace ScoreTest

/-- Condition the actual physical law on the fixed quantitative mass floor. -/
noncomputable def highOutput (T : ScoreTest) (B : ClassBounds) : ScoreTest :=
  { T with law := tagTable T.law (Cut.PacketSystem.outputFloorTag T.system B T.labels) true }

def HasOutputFloor (T : ScoreTest) (B : ClassBounds) : Prop :=
  ∀ O j, 0 < T.law O j →
    T.system.ε ^ (4 * B.Hhi + 2) * (∑ i, ‖T.system.co i‖ ^ 2) ≤ T.system.mass O

/-- Near saturation supplies a concrete floor-supported law on the same
system and aperture labels. The threshold precedes all finite systems. -/
theorem uniform_highOutput {γ β δ : ℝ} {B : ClassBounds}
    (hB : B.Valid) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hβ : 0 ≤ β)
    (hG : PacketGrowth γ β) (hδ : 0 < δ) (hgap : 8 * δ ≤ β * B.tlo) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.deficit γ β ≤ δ →
      (1 / 2 : ℝ) ≤ tagMass T.law
        (Cut.PacketSystem.outputFloorTag T.system B T.labels) true ∧
      (T.highOutput B).Valid B γ ∧ (T.highOutput B).HasOutputFloor B ∧
      (T.highOutput B).deficit γ β ≤ 4 * δ := by
  obtain ⟨ε₀, hε₀, hfloor⟩ :=
    Cut.PacketSystem.uniform_high_output_law B hB hγ hγ1 hβ hG hδ hgap
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε hsat
  have hℓ := PacketSystem.ℓ_pos_of_inClass hT.1
  have hscore : (T.rootBound + β * T.system.t - δ) * T.system.ℓ ≤ T.score γ := by
    apply (le_div_iff₀ hℓ).mp
    unfold deficit nscore at hsat
    linarith
  obtain ⟨hprob, hlaw, hmass, hlow⟩ := hfloor T.system hT.1 hε
    T.rootBound hT.2.1 T.labels T.law T.aperture hT.2.2 hscore
  refine ⟨hprob, ⟨hT.1, hT.2.1, hlaw⟩, hmass, ?_⟩
  have hlower := (le_div_iff₀ hℓ).mpr hlow
  change T.rootBound + β * T.system.t - 4 * δ ≤
    (T.highOutput B).score γ / T.system.ℓ at hlower
  change T.rootBound + β * T.system.t -
    (T.highOutput B).score γ / T.system.ℓ ≤ 4 * δ
  linarith

end ScoreTest

end Submission.Obl.br3_forced_root_gap_rate_improvement
