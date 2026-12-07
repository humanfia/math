
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.ArcData
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CrosscutCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.HalfDisk

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Set Topology
variable {Y : Type*} [TopologicalSpace Y]
variable {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.e0XFun, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:19-21, lib 73afa41051ce.
/-- The unrounded map of candidate `X`, as a function. -/
noncomputable def e0XFun (ad : ArcData d) (z : Disk) : Y :=
  if (z : ℂ).im ≤ 0 then d (ad.eα z) else d (ad.eβ z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.diskReflect_eq_self_of_im_eq_zero, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:23-29, lib 73afa41051ce.
private theorem diskReflect_eq_self_of_im_eq_zero (z : Disk) (hz : (z : ℂ).im = 0) :
    diskReflect z = z := by
  apply Subtype.ext
  apply Complex.ext
  · rfl
  · change -(z : ℂ).im = (z : ℂ).im
    rw [hz, neg_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_e0XFun, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:31-38, lib 73afa41051ce.
theorem continuous_e0XFun (ad : ArcData d) : Continuous (e0XFun ad) := by
  refine Continuous.if_le (d.continuous.comp ad.eα.continuous)
    (d.continuous.comp ad.eβ.continuous)
    (Complex.continuous_im.comp continuous_subtype_val) continuous_const ?_
  intro z hz
  obtain ⟨t, rfl⟩ := (mem_range_realDiameter_iff z).mpr hz
  rw [ad.eα_diam, ad.eβ_diam]
  exact ad.d_αβ t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.e0X, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:40-41, lib 73afa41051ce.
/-- Candidate `X` before rounding. -/
noncomputable def e0X (ad : ArcData d) : C(Disk, Y) := ⟨e0XFun ad, continuous_e0XFun ad⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.e0X_apply, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:43-44, lib 73afa41051ce.
theorem e0X_apply (ad : ArcData d) (z : Disk) :
    e0X ad z = if (z : ℂ).im ≤ 0 then d (ad.eα z) else d (ad.eβ z) := rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.e0YFun, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:46-50, lib 73afa41051ce.
/-- The unrounded map of candidate `Y`, as a function. -/
noncomputable def e0YFun (ad : ArcData d) (z : Disk) : Y :=
  if (ad.eα.symm z : ℂ).im ≤ 0 then d (ad.eβ (diskReflect (ad.eα.symm z)))
  else if 0 ≤ (ad.eβ.symm z : ℂ).im then d (ad.eα (diskReflect (ad.eβ.symm z)))
  else d z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_e0YFun_inner, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:52-68, lib 73afa41051ce.
/-- The inner branch of `e0YFun`: `D₃` reattached along `α`, identity elsewhere. -/
private theorem continuous_e0YFun_inner (ad : ArcData d) :
    Continuous (fun z : Disk => if 0 ≤ (ad.eβ.symm z : ℂ).im then
      d (ad.eα (diskReflect (ad.eβ.symm z))) else d z) := by
  refine Continuous.if_le
    (d.continuous.comp (ad.eα.continuous.comp (diskReflect.continuous.comp
      ad.eβ.symm.continuous)))
    d.continuous continuous_const
    (Complex.continuous_im.comp (continuous_subtype_val.comp ad.eβ.symm.continuous)) ?_
  intro z hz
  have hz' : ((ad.eβ.symm z : Disk) : ℂ).im = 0 := hz.symm
  obtain ⟨t, ht⟩ := (mem_range_realDiameter_iff _).mpr hz'
  have hze : z = ad.β t := by
    rw [← ad.eβ_diam, ht, Homeomorph.apply_symm_apply]
  change d (ad.eα (diskReflect (ad.eβ.symm z))) = d z
  rw [diskReflect_eq_self_of_im_eq_zero _ hz', ← ht, ad.eα_diam, hze]
  exact ad.d_αβ t

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.continuous_e0YFun, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:70-88, lib 73afa41051ce.
theorem continuous_e0YFun (ad : ArcData d) : Continuous (e0YFun ad) := by
  refine Continuous.if_le
    (d.continuous.comp (ad.eβ.continuous.comp (diskReflect.continuous.comp
      ad.eα.symm.continuous)))
    (continuous_e0YFun_inner ad)
    (Complex.continuous_im.comp (continuous_subtype_val.comp ad.eα.symm.continuous))
    continuous_const ?_
  intro z hz
  have hz' : ((ad.eα.symm z : Disk) : ℂ).im = 0 := hz
  obtain ⟨t, ht⟩ := (mem_range_realDiameter_iff _).mpr hz'
  have hze : z = ad.α t := by
    rw [← ad.eα_diam, ht, Homeomorph.apply_symm_apply]
  have hnot : ¬ 0 ≤ (ad.eβ.symm z : ℂ).im := by
    intro h
    exact ad.away _ h t (by rw [Homeomorph.apply_symm_apply, hze])
  change d (ad.eβ (diskReflect (ad.eα.symm z))) =
    if 0 ≤ (ad.eβ.symm z : ℂ).im then d (ad.eα (diskReflect (ad.eβ.symm z))) else d z
  rw [ite_eq_right hnot, diskReflect_eq_self_of_im_eq_zero _ hz', ← ht, ad.eβ_diam, hze]
  exact (ad.d_αβ t).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.e0Y, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:90-91, lib 73afa41051ce.
/-- Candidate `Y` before rounding. -/
noncomputable def e0Y (ad : ArcData d) : C(Disk, Y) := ⟨e0YFun ad, continuous_e0YFun ad⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.e0Y_apply, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/Candidates.lean:93-96, lib 73afa41051ce.
theorem e0Y_apply (ad : ArcData d) (z : Disk) :
    e0Y ad z = if (ad.eα.symm z : ℂ).im ≤ 0 then d (ad.eβ (diskReflect (ad.eα.symm z)))
      else if 0 ≤ (ad.eβ.symm z : ℂ).im then d (ad.eα (diskReflect (ad.eβ.symm z)))
      else d z := rfl

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
