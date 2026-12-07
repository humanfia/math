import Submission.Obl.Disk__framingKernelFromSixthHomotopy.Cube
import Submission.Lib.CutTorusFrameCap
import Submission.Obl.Surgery__cutTorusClutchingPeriod.CoverIntegral
import Submission.Obl.Surgery__cutTorusClutchingPeriod.FrameTorsion
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutCap

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Lib TetrahedronTorus TetrahedronIntegral
open scoped ContDiff

noncomputable section

/-- A smooth filling of the marked frame on a positive angular cover. -/
theorem exists_coverFilling (T : CutTorus) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Panels.CutCap.Filling (timeCover T n)) := by
  obtain ⟨e,he⟩ := Submission.Obl.Disk__framingKernelFromSixthHomotopy.exists_cube_disk 4
  obtain ⟨K⟩ := CutTorusFrameCap.exists_smooth_cap T e he fifthFrame_isOfFinOrder
  refine ⟨K.degree,K.positive,⟨{
    frame := fun z ↦ K.field ((1-z.1.1,z.1.2),z.2)
    smooth := K.smooth.comp (((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
    periodic := fun s x ↦ K.periodic (1-s) x
    bijective := fun _ _ _ ↦ K.invertible _
    collar := ⟨K.radius,K.radius_lt,fun _ _ _ h ↦ K.collar _ _ h.le⟩
    center := fun t x ↦ K.finish _ (by norm_num) t x
    rim := fun t x ↦ (K.start _ (by norm_num) t x).trans ?_
  }⟩⟩
  rfl

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod
