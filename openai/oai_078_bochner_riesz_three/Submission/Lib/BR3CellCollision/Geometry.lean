/- Adapted from: here:o161
Own x0586 PencilCoarsening.lean, affine parameter geometry. -/
import Submission.Lib.BR3TwoSided.Repair

namespace Submission.Lib.BR3CellCollision

open Submission.Lib.BR3TwoSided

open scoped BigOperators

noncomputable def localLine (a : ℝ) (z l : Plane) : Plane :=
  WithLp.toLp 2 ![l 0, (l 1 + l 0 * z 0 - z 1) / (4 * a)]

/-- Original pencil neighbours stay close after zooming a source point cell.
The small intercept difference is obtained from the SAME original pin. -/
theorem localLine_close {ρ a h : ℝ} {x z l l' : Plane}
    (ha : 0 < a) (hh : 0 ≤ h) (hρah : ρ ≤ a * h)
    (hx : |x 0 - z 0| ≤ a) (hslope : |l 0 - l' 0| ≤ h)
    (hl : |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hl' : |x 1 - l' 0 * x 0 - l' 1| ≤ ρ) :
    dist (localLine a z l) (localLine a z l') ≤ 2 * h := by
  have hab (u v : ℝ) : |u - v| ≤ |u| + |v| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
  have herr : |(x 1 - l 0 * x 0 - l 1) - (x 1 - l' 0 * x 0 - l' 1)| ≤ 2 * ρ :=
    (hab _ _).trans (by linarith)
  have hnum : |(l 1 + l 0 * z 0 - z 1) - (l' 1 + l' 0 * z 0 - z 1)| ≤ 3 * a * h := by
    calc
      _ = |(l 0 - l' 0) * (z 0 - x 0) -
          ((x 1 - l 0 * x 0 - l 1) - (x 1 - l' 0 * x 0 - l' 1))| := by congr 1; ring
      _ ≤ |(l 0 - l' 0) * (z 0 - x 0)| +
          |(x 1 - l 0 * x 0 - l 1) - (x 1 - l' 0 * x 0 - l' 1)| := hab _ _
      _ ≤ h * a + 2 * ρ := by
        apply add_le_add _ herr
        rw [abs_mul]
        exact mul_le_mul hslope (by simpa only [abs_sub_comm] using hx) (abs_nonneg _) hh
      _ ≤ _ := by nlinarith
  have hb : |localLine a z l 1 - localLine a z l' 1| ≤ 3 * h / 4 := by
    change |(l 1 + l 0 * z 0 - z 1) / (4 * a) -
      (l' 1 + l' 0 * z 0 - z 1) / (4 * a)| ≤ 3 * h / 4
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 4 * a)]
    apply (div_le_iff₀ (by positivity : 0 < 4 * a)).mpr
    nlinarith only [hnum]
  have hd := Submission.Lib.BR3Incidence.plane_dist_le (localLine a z l) (localLine a z l')
  change dist (localLine a z l) (localLine a z l') ≤
    |l 0 - l' 0| + |localLine a z l 1 - localLine a z l' 1| at hd
  linarith

end Submission.Lib.BR3CellCollision
