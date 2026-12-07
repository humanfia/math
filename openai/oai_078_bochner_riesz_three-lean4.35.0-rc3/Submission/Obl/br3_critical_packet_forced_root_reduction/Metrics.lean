/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Metrics.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474
at 596eb1ff42cc0a1a12cccbece1ae2e0be4f2321b, file
Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/Global/Basic.lean.
The score and deficit calculations are retained; the duration normalization
calculation is new here.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.CanonicalSaturation

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace ScoreTest

noncomputable def nscore (T : ScoreTest) (γ : ℝ) : ℝ := T.score γ / T.system.ℓ

noncomputable def deficit (T : ScoreTest) (γ β : ℝ) : ℝ :=
  T.rootBound + β * T.system.t - T.nscore γ

theorem deficit_ge_of_score_le {T : ScoreTest} {γ β ν : ℝ} (hℓ : 0 < T.system.ℓ)
    (h : T.score γ ≤ (T.rootBound + (β + ν) * T.system.t) * T.system.ℓ) :
    -(ν * T.system.t) ≤ T.deficit γ β := by
  unfold deficit nscore
  have := (div_le_iff₀ hℓ).mpr h
  linarith

theorem deficit_lt_of_lt_score {T : ScoreTest} {γ β η : ℝ} (hℓ : 0 < T.system.ℓ)
    (h : (T.rootBound + (β - η) * T.system.t) * T.system.ℓ < T.score γ) :
    T.deficit γ β < η * T.system.t := by
  unfold deficit nscore
  have := (lt_div_iff₀ hℓ).mpr h
  linarith

theorem nscore_unitDuration {T : ScoreTest} {B : ClassBounds} {γ : ℝ}
    (hB : B.Valid) (hT : T.Valid B γ) :
    (ScoreTest.unitDuration T).nscore γ = T.nscore γ / T.system.t := by
  unfold nscore
  rw [score_unitDuration hB hT]
  change T.score γ / ((PacketSystem.reclock T.system) T.system.t).ℓ = _
  rw [PacketSystem.ℓ_reclock T.system hT.1.1, div_mul_eq_div_div]
  ring

theorem deficit_unitDuration {T : ScoreTest} {B : ClassBounds} {γ β : ℝ}
    (hB : B.Valid) (hT : T.Valid B γ) :
    (ScoreTest.unitDuration T).deficit γ β = T.deficit γ β / T.system.t := by
  have ht := PacketSystem.t_pos_of_inClass hB hT.1
  unfold deficit
  rw [nscore_unitDuration hB hT, duration_unitDuration hB hT]
  change T.rootBound / T.system.t + β * 1 - T.nscore γ / T.system.t = _
  field_simp
  <;> ring

end ScoreTest

theorem PacketGrowth.deficit_ge {γ β : ℝ} (hG : PacketGrowth γ β) {B : ClassBounds}
    (hB : B.Valid) {ν : ℝ} (hν : 0 < ν) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      -(ν * T.system.t) ≤ T.deficit γ β := by
  obtain ⟨ε₀, hε₀, H⟩ := hG B hB ν hν
  refine ⟨ε₀, hε₀, fun T hT hε => ?_⟩
  exact ScoreTest.deficit_ge_of_score_le (PacketSystem.ℓ_pos_of_inClass hT.1)
    (H T.system hT.1 hε T.rootBound hT.2.1 T.labels T.law T.aperture hT.2.2)

end Submission.Obl.br3_critical_packet_forced_root_reduction
