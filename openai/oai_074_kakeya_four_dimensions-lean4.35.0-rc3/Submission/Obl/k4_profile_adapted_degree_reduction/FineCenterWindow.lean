import Submission.Obl.k4_profile_adapted_degree_reduction.NativeEngineLines

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set

noncomputable section

/-- One genuine fine-center contact controls that center relative to
the common coarse class, hence relative to every old own intercept. -/
theorem coarse_fine_window_center_bound {ι : Type*}
    (f : ι → ℝ → ℝ) (Lines : Set ι) (I : Set ℝ) (start : ℝ) (hstart : start ∈ I)
    (E width coarse fine delta : ℝ) (hdelta : 0 < delta)
    (hcoarse : ∀ l ∈ Lines, ∀ t ∈ I, |f l t-coarse| ≤ E+width)
    (hcontact : ∃ l ∈ Lines, ∃ t ∈ I, |f l t-fine| ≤ 5*E) :
    ∀ l ∈ Lines, |delta⁻¹*(f l start-fine)| ≤ (7*E+2*width)/delta := by
  obtain ⟨anchor,hAnchor,time,hTime,hFine⟩ := hcontact
  have hCoarse := hcoarse anchor hAnchor time hTime
  have hCenters : |coarse-fine| ≤ 6*E+width := by
    calc
      _ = |(f anchor time-fine)-(f anchor time-coarse)| := by congr 1 <;> ring
      _ ≤ |f anchor time-fine|+|f anchor time-coarse| := abs_sub _ _
      _ ≤ 5*E+(E+width) := add_le_add hFine hCoarse
      _ = _ := by ring
  intro l hl
  have hh : |f l start-fine| ≤ 7*E+2*width := by
    calc
      _ = |(f l start-coarse)+(coarse-fine)| := by congr 1 <;> ring
      _ ≤ |f l start-coarse|+|coarse-fine| := abs_add_le _ _
      _ ≤ (E+width)+(6*E+width) := add_le_add (hcoarse l hl start hstart) hCenters
      _ = _ := by ring
  rw [abs_mul,abs_of_pos (inv_pos.mpr hdelta)]
  exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hdelta.le)).trans_eq (by ring)

/-- The selected engine width is nine times the coarse normalized width,
once the original fit error is below that width. -/
theorem normalized_center_bound_by_width {E width delta : ℝ} (hdelta : 0 < delta)
    (hfit : E/delta ≤ width/delta) :
    (7*E+2*width)/delta ≤ 9*(width/delta) := by
  have hE : E ≤ width := (div_le_div_iff_of_pos_right hdelta).mp hfit
  have hh : 7*E+2*width ≤ 9*width := by linarith
  exact (div_le_div_of_nonneg_right hh hdelta.le).trans_eq (by ring)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
