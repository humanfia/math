import ChallengeDeps
import Submission.Obl.Root.CleanCrossing
import Submission.Seed.Quadrisecant.ChildA
import Submission.Obl.qsec_c1_isotopy_of_clean_crossing

open LeanEval.KnotTheory.Quadrisecant

namespace Submission

theorem smooth_knot_has_quadrisecant {r : ℝ → Space} (_hknot : IsSmoothKnot r) (_hnontrivial : ¬ IsUnknotted r) :
    HasQuadrisecant r := by
  by_contra hq
  obtain ⟨δ₀, hδ₀, hB2⟩ := qsec_c1_isotopy_of_clean_crossing r _hknot
  let δ : ℝ := min (δ₀ / 2) 1
  have hδpos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδlt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδpi : δ < Real.pi / 2 := by
    have h1 : δ ≤ 1 := min_le_right _ _
    linarith [Real.pi_gt_three]
  obtain ⟨H, hH, hd, hdH, hs, h0, h1⟩ :=
    hB2 δ hδpos hδlt (Obl.Root.clean_crossing r _hknot hq δ hδpos hδpi)
  exact _hnontrivial
    (Seed.Quadrisecant.isUnknotted_of_c1_isotopy r _hknot H hH hd hdH hs h0 h1)

end Submission
