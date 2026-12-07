import Submission.Obl.br3_rw_epsilon_gain.GeneralAffineGain
import Submission.Obl.br3_rw_epsilon_gain.UniformParameters

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralAffine

/-- One positive gain and one set of constants work throughout each compact
strict-middle parameter range, with arbitrary comparable real fiber mass. -/
theorem uniform_dimension_gain {κ : ℝ} (hκ : 0 < κ) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        Submission.Lib.BR3AffineGain.Affine.NormalChart.GainAt s d e η D c := by
  apply Submission.Obl.br3_rw_epsilon_gain.NormalChart.uniform_gain_on_middle_parameters
    (hκ := hκ)
  intro s d hs hs1 hsd _
  by_cases hd : d ≤ 1
  · exact dimension_gain hs hsd hd
  · exact Submission.Lib.BR3AffineGain.Affine.NormalChart.dimension_gain_ge_one hs hs1 (le_of_not_ge hd)

end Submission.Obl.br3_rw_epsilon_gain.GeneralAffine
