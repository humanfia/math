import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalGroupSources
import Submission.Obl.k4_clean_cover_graph_atlas.CleanCaps

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory

noncomputable section

/-- Four original fit errors make an actual intercept group wide enough for
terminal prediction.  The width still has the full original time precision. -/
theorem AtlasData.original_group_width_budget {W C : ℕ} (d : AtlasData W C)
    {Nk α e L : ℝ} (r : ℕ → ℝ) (T : ℕ → ℕ)
    (hN : 1 ≤ Nk)
    (hwindow : r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk) ≤ L)
    (heclock : 0 ≤ e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) :
    0 < 4*d.originalFitError Nk r T α e ∧
      δ Nk L ≤ δ Nk (r d.i) ∧
      d.originalFitError Nk r T α e+2*Nk^α*δ Nk L ≤
        4*d.originalFitError Nk r T α e := by
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hE : 0 < d.originalFitError Nk r T α e := by
    dsimp only [AtlasData.originalFitError, δ]
    positivity
  have hterm : δ Nk L ≤ δ Nk (r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) :=
    Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN hwindow
  have hbase : δ Nk (r d.i+e*(Real.log ((2 : ℝ)^T d.i)/Real.log Nk)) ≤ δ Nk (r d.i) :=
    Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN (by linarith)
  refine ⟨by positivity, hterm.trans hbase, ?_⟩
  have hh := mul_le_mul_of_nonneg_left hterm (Real.rpow_nonneg hN0.le α)
  change Nk^α*δ Nk L ≤ d.originalFitError Nk r T α e at hh
  nlinarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction
