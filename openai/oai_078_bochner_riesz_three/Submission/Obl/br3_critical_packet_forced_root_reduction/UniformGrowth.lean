import Submission.Obl.br3_critical_packet_forced_root_reduction.Metrics
import Submission.Obl.br3_critical_packet_forced_root_reduction.Global.Composition

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

/-- On a fixed analytic class the growth error may be made additive,
uniformly over all finite systems and physical endpoint laws. -/
theorem PacketGrowth.uniform_nscore_le {γ β err : ℝ} (hG : PacketGrowth γ β)
    {B : ClassBounds} (hB : B.Valid) (herr : 0 < err) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ T : ScoreTest, T.Valid B γ → T.system.ε < ε₀ →
      T.nscore γ ≤ T.rootBound + β * T.system.t + err := by
  have hHhi : 0 < B.Hhi := (hB.2.1.trans_le hB.2.2.1).trans_le hB.2.2.2.1
  let ν := err / (B.Hhi + 1)
  have hν : 0 < ν := div_pos herr (by positivity)
  obtain ⟨ε₀, hε₀, hupper⟩ := PacketGrowth.deficit_ge hG hB hν
  refine ⟨ε₀, hε₀, ?_⟩
  intro T hT hε
  have ht : T.system.t ≤ B.Hhi := hT.1.2.2.2.2.2.2.1.trans hT.1.2.2.2.2.1
  have hνt := mul_le_mul_of_nonneg_left ht hν.le
  have hνerr : ν * (B.Hhi + 1) = err := by dsimp [ν]; field_simp
  have hh := hupper T hT hε
  unfold ScoreTest.deficit at hh
  nlinarith only [hh, hνt, hνerr, hν.le]

namespace CompositionData

/-- The whole-class benchmark is bounded by growth on the actual earlier
test already constructed by physical composition. -/
theorem Kstar_le_of_earlier_growth {T : ScoreTest} (A : CompositionData T)
    {γ β d err : ℝ} {B' Bₑ : ClassBounds}
    (hrel : A.IsRel γ B' Bₑ d 0 err)
    (hupper : ∀ U : ScoreTest, U.Valid Bₑ γ → U.system.ε = T.system.ε →
      U.nscore γ ≤ U.rootBound + β * U.system.t + err) :
    A.Kstar 0 ≤ T.rootBound + β * (T.system.t - d) + 2 * err := by
  obtain ⟨U, hU, hsame, ht, hK, hlow⟩ := hrel.2.1
  have hu := hupper U hU (PacketSystem.ε_of_sameInput hsame)
  rw [ht, hK] at hu
  linarith only [hu, hlow]

end CompositionData

end Submission.Obl.br3_critical_packet_forced_root_reduction
