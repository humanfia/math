import Submission.Lib.ContactMonopole

-- From the o008 team, x0017 and x0021, ChartMeasure.lean on x0024 at 32ca354.

/-! # Comparing coordinate volume on a finite smooth box cover -/

namespace Submission.Obl.Weinstein__framedPrimitivePairing

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open MeasureTheory Set Metric
open scoped ENNReal NNReal Manifold ContDiff BigOperators

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

private abbrev doubleBox := closedBall (0 : BoxSpace) 2

private theorem box_subset_doubleBox : box ⊆ doubleBox := by
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  exact ⟨(abs_le.2 ⟨hs.1.le, hs.2.le⟩).trans (by norm_num),
    (show ‖z‖ < 1 by simpa [mem_ball] using hz).le.trans (by norm_num)⟩

private theorem measurable_box : MeasurableSet box :=
  measurableSet_Ioo.prod measurableSet_ball

/-- Volume in the open unit part of one coordinate chart. -/
def chartVolume (e : OpenPartialHomeomorph BoxSpace M) : Measure M :=
  (volume.restrict box).map e

/-- A finite reference measure assembled from the given covering charts. -/
def coverVolume (c : BoxCover I M) : Measure M :=
  ∑ i, chartVolume (c.chart i)

private theorem finite_box_volume : IsFiniteMeasure ((volume : Measure BoxSpace).restrict box) :=
  isFiniteMeasure_restrict.mpr ((measure_mono box_subset_doubleBox).trans_lt
    (isCompact_closedBall _ _).measure_lt_top).ne

omit [T2Space M] [BorelSpace M] in
theorem coverVolume_finite (c : BoxCover I M) : IsFiniteMeasure (coverVolume c) := by
  have := finite_box_volume
  unfold coverVolume chartVolume
  infer_instance

omit [T2Space M] [IsManifold I ∞ M] in

end
end Submission.Obl.Weinstein__framedPrimitivePairing
