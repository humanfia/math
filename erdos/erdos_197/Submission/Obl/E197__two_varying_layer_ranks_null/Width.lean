import Submission.Lib.RealReflection

open Filter MeasureTheory Set
open scoped ENNReal

namespace Submission.Obl.E197__two_varying_layer_ranks_null

/-- The two angular tiles through a stable phase reflect to an interval of length
`2 * width y + width z`.  When this fits in three tiles at the reflected layer,
the widths agree almost everywhere on the positive ray. -/
theorem exists_ae_eq_width_of_reflection {width : ℝ → ℝ} {colour : ℝ → Bool}
    (hw : Measurable width) (hc : Measurable colour)
    (hreflect : ∀ᵐ p ∂(volume : Measure ℝ).prod volume,
      0 < p.1 → 0 < p.2 → colour p.1 = colour p.2 → 0 < 2 * p.2 - p.1 →
        2 * width p.2 + width p.1 ≤ 3 * width (2 * p.2 - p.1)) :
    ∃ w : ℝ, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), width x = w := by
  let A (q : ℚ) : Set ℝ := Ioi 0 ∩ width ⁻¹' Ioi (q : ℝ)
  have hA (q : ℚ) : MeasurableSet (A q) := measurableSet_Ioi.inter (hw measurableSet_Ioi)
  have hcut (q : ℚ) : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      (q : ℝ) < width x ↔ volume (A q) ≠ 0 := by
    by_cases h : volume (A q) = 0
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h)] with x hx hnot
      exact ⟨fun hlt => (hnot ⟨hx, hlt⟩).elim, fun hn => (hn h).elim⟩
    · have hm := Submission.Lib.RealReflection.ae_mem_of_ae_same_class_reflection
          (hA q) inter_subset_left h hc (by
            filter_upwards [hreflect] with p hp
            rintro ⟨hx, hqx⟩ ⟨hy, hqy⟩ heq hz
            refine ⟨hz, ?_⟩
            change (q : ℝ) < width p.1 at hqx
            change (q : ℝ) < width p.2 at hqy
            change (q : ℝ) < width (2 * p.2 - p.1)
            linarith [hp hx hy heq hz])
      exact hm.mono fun _ hx => ⟨fun _ => h, fun _ => hx.2⟩
  have hcuts := ae_all_iff.mpr hcut
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot := ae_neBot.mpr (by simp)
  obtain ⟨y, hy⟩ := hcuts.exists
  refine ⟨width y, hcuts.mono fun x hx => ?_⟩
  apply le_antisymm <;> apply le_of_not_gt
  · intro h
    obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn h
    exact hyq.not_gt ((hy q).mpr ((hx q).mp hqx))
  · intro h
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn h
    exact hxq.not_gt ((hx q).mpr ((hy q).mp hqy))

end Submission.Obl.E197__two_varying_layer_ranks_null
