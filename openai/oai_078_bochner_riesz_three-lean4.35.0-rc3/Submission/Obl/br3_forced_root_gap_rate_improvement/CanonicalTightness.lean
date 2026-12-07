-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/CanonicalTightness.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/CanonicalTightness.lean.
Earlier source attribution, where present, is preserved below.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Metrics

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

theorem ScoreTest.deficit_canonicalRoot_le {T : ScoreTest} {B : ClassBounds}
    {γ β : ℝ} (hT : T.Valid B γ) :
    (T.canonicalRoot γ).deficit γ β ≤ T.deficit γ β := by
  have hroot := ScoreTest.canonicalRoot_le hT
  change PacketSystem.rootLevel T.system γ + β * T.system.t - T.nscore γ ≤
    T.rootBound + β * T.system.t - T.nscore γ
  linarith

/-- A nearly saturated supplied certificate must be close to the actual
least certificate. The threshold is uniform over the finite tests. -/
theorem PacketGrowth.rootBound_sub_rootLevel_le {γ β : ℝ}
    (hG : PacketGrowth γ β) (hγ : 0 ≤ γ) {B : ClassBounds}
    (hB : B.Valid) {ν : ℝ} (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest,
      T.Valid B γ → T.system.ε < ε₀ →
      T.rootBound - PacketSystem.rootLevel T.system γ ≤
        T.deficit γ β + ν * T.system.t := by
  obtain ⟨ε₀, hε₀, hbound⟩ := PacketGrowth.deficit_ge hG hB hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε
  have h := hbound (T.canonicalRoot γ) (ScoreTest.valid_canonicalRoot hγ hT) hε
  change -(ν * T.system.t) ≤
    PacketSystem.rootLevel T.system γ + β * T.system.t - T.nscore γ at h
  change T.rootBound - PacketSystem.rootLevel T.system γ ≤
    T.rootBound + β * T.system.t - T.nscore γ + ν * T.system.t
  linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement
