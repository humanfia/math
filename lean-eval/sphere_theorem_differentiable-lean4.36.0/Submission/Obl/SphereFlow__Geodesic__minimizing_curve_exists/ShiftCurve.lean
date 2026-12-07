import Mathlib

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation carries the corresponding within-neighborhood filter to the original one. -/
theorem tendsto_shift_within (S : Set ℝ) (t : ℝ) :
    Tendsto (fun h : ℝ => t + h) (𝓝[(fun h : ℝ => t + h) ⁻¹' S] 0) (𝓝[S] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun h : ℝ => t + h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto (0 : ℝ)).mono_left
      (show 𝓝[(fun h : ℝ => t + h) ⁻¹' S] 0 ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
  · exact self_mem_nhdsWithin

/-- A within derivative at zero of the translated curve is the original derivative. -/
theorem hasDerivWithinAt_of_shift {γ : ℝ → E} {S : Set ℝ} {t : ℝ} {v : E}
    (hγ : HasDerivWithinAt (fun h => γ (t + h)) v ((fun h : ℝ => t + h) ⁻¹' S) 0) :
    HasDerivWithinAt γ v S t := by
  have hh : HasDerivWithinAt (fun h => γ (t + h)) v ((fun h : ℝ => t + h) ⁻¹' S) (t - t) := by
    simpa only [sub_self] using hγ
  have hmaps : MapsTo (fun u : ℝ => u - t) S ((fun h : ℝ => t + h) ⁻¹' S) := by
    intro u hu
    simpa only [mem_preimage, ← add_sub_assoc, add_sub_cancel_left] using hu
  have h := hh.scomp (h := fun u : ℝ => u - t) t (((hasDerivAt_id t).sub_const t).hasDerivWithinAt) hmaps
  simpa only [Function.comp_def, id_eq, ← add_sub_assoc, add_sub_cancel_left, one_smul] using h

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
