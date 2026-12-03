import Submission.Obl.k4_narrow_projected_row_parents.RowField

namespace Submission.Obl.k4_narrow_projected_row_parents

open MeasureTheory Set Filter
open Submission.Obl.k4_general_parent_projected_layers
open Submission.Obl.k4_general_parent_projected_layers.PreparedModel
open PreparedModel

variable {α : Type} [MeasurableSpace α]

/-- Increasing the common list budget preserves the parent and its incidences. -/
def ParentLists.mono_bound {p : Parameters} {a : PreparedModel α}
    {k : ℕ} {r ξ E M M' : ℝ} (PL : ParentLists p a k r ξ E M)
    (hM : 0 < M) (hMM' : M ≤ M') : ParentLists p a k r ξ E M' := by
  refine { PL with
    mass := ?_
    pos_bound := fun z hz => (PL.pos_bound z hz).trans hMM'
    vel_bound := fun z hz => (PL.vel_bound z hz).trans hMM'
    yv_bound := fun z hz => (PL.yv_bound z hz).trans hMM'
    L_card := fun c w => (PL.L_card c w).trans hMM'
    joint_cap := ?_ }
  · apply le_trans _ PL.mass
    have hdiv := div_le_div_of_nonneg_left (q_pos a k r).le hM hMM'
    gcongr
  · intro c v₀
    apply (PL.joint_cap c v₀).trans
    gcongr

end Submission.Obl.k4_narrow_projected_row_parents
