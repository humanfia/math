-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/TypeIIRegluing.lean, in this LOT tree.
-- Adapted from o005/x0066, commit c2a3d7c, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIIRegluing.lean.
import Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush

namespace Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush.Model

open Set Metric TypeIISurface
open scoped unitInterval ContDiff

noncomputable section

variable (M : Model)

/-- Three-ball with a drilled tunnel and two interior balls excised. -/
def clearance (x : V) := min (M.R-‖x‖) (min (‖x.fst‖-M.r) (min (‖x-peg‖-M.r) (‖x-mark‖-M.r/2)))
def region : Set V := {x | 0 ≤ M.clearance x}

theorem continuous_clearance : Continuous M.clearance :=
  (continuous_const.sub continuous_norm).min ((((WithLp.continuous_fst 2 ℂ ℝ).norm).sub continuous_const).min
    ((((continuous_id.sub continuous_const).norm).sub continuous_const).min
      (((continuous_id.sub continuous_const).norm).sub continuous_const)))

theorem compact_region : IsCompact M.region :=
  (isCompact_closedBall (0 : V) M.R).of_isClosed_subset
    (isClosed_le continuous_const M.continuous_clearance)
    (fun _ hx ↦ mem_closedBall_zero_iff.mpr (sub_nonneg.mp (hx.trans (min_le_left ..))))

theorem clearance_frontier {x : V} (hx : x ∈ frontier M.region) : M.clearance x ≤ 0 := by
  by_contra! h
  have hs : {y | 0 < M.clearance y} ⊆ M.region := fun y (hy : 0 < M.clearance y) ↦
    show 0 ≤ M.clearance y from hy.le
  exact hx.2 (interior_maximal hs (isOpen_lt continuous_const M.continuous_clearance) h)

theorem fixed_collar (s : ℝ) (x : V) (hx : M.clearance x < M.r/3) : M.move (s,1) x = x := by
  by_cases hs : s ∈ Icc (0:ℝ) 1
  · let u : I := ⟨s,hs⟩
    unfold clearance at hx
    simp only [min_lt_iff] at hx
    rcases hx with h | h | h | h
    · exact M.exterior u 1 x (by linarith [M.positive])
    · exact M.tunnel u 1 x (by linarith [M.positive])
    · exact M.stationaryBall u 1 x (by linarith [M.positive])
    · exact M.return_mark u x (by linarith [M.positive])
  · have h : s < 0 ∨ 1 < s := by simpa only [mem_Icc,not_and_or,not_le] using hs
    rw [M.parameter_collar s 1 (h.imp (by intro; linarith) (by intro; linarith))]
    rfl

end
end Submission.Obl.Surgery__movingMeridianMoment.TypeIIPush.Model
