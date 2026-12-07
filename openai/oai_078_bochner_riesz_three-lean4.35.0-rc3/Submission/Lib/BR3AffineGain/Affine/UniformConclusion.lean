-- Adapted from this workspace o005, x0114 commit 85fced0, UniformConclusion.lean.
import Submission.Lib.BR3AffineGain.Affine.EpsilonConclusion
import Submission.Lib.BR3AffineGain.Affine.UniformGain

namespace Submission.Lib.BR3AffineGain.Affine.NormalChart

/-- One positive gain and one set of constants work on any compact subinterval
of `(0,1)`, uniformly in all point dimensions slightly below one and above. -/
theorem uniform_dimension_gain {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKrange : K ⊆ Set.Ioo (0 : ℝ) 1) :
    ∃ e ν η D c : ℝ, 0 < e ∧ 0 < ν ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s ∈ K, ∀ d : ℝ, 1 - ν ≤ d → GainAt s d e η D c :=
  uniform_gain_on_compact_of_bush set_bush_input hK hKne hKrange

/-- The compact range convention commonly used in a scale induction. -/
theorem uniform_dimension_gain_interval {κ : ℝ} (hκ : 0 < κ) (hκ2 : κ ≤ 1 / 2) :
    ∃ e ν η D c : ℝ, 0 < e ∧ 0 < ν ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s : ℝ, κ ≤ s → s ≤ 1 - κ →
        ∀ d : ℝ, 1 - ν ≤ d → GainAt s d e η D c := by
  obtain ⟨e, ν, η, D, c, he, hν, hη, hD, hc, h⟩ :=
    uniform_dimension_gain (K := Set.Icc κ (1 - κ)) isCompact_Icc
      (Set.nonempty_Icc.mpr (by linarith)) (by
        intro s hs
        exact ⟨hκ.trans_le hs.1, by linarith [hs.2]⟩)
  exact ⟨e, ν, η, D, c, he, hν, hη, hD, hc,
    fun s hs hs' d hd => h s ⟨hs, hs'⟩ d hd⟩

end Submission.Lib.BR3AffineGain.Affine.NormalChart
