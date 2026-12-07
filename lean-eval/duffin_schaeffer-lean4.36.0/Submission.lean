import Submission.Truncation
import Submission.PositiveMeasureFinal

open MeasureTheory

namespace Submission

theorem duffin_schaeffer (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) :
    volume (addWellApproximable UnitAddCircle δ) = 1 ↔
      ¬ Summable fun n : ℕ => n.totient * δ n := by
  constructor
  · intro hvolume hsummable
    exact (Helpers.volume_addWellApproximable_ne_one_of_summable δ hsummable) hvolume
  · intro hnonsummable
    obtain ⟨ε, hε, hεδ, hε_zero, hε_diverges⟩ :=
      Truncation.exists_divergence_preserving_truncation δ hδ hnonsummable
    have hpos := PositiveMeasureFinal.volume_addWellApproximable_pos
      hε hε_zero hε_diverges
    have hae := Helpers.ae_addWellApproximable_of_tendsto_of_volume_pos hε_zero hpos
    exact Helpers.volume_addWellApproximable_eq_one_of_mono_ae hεδ hae

end Submission
