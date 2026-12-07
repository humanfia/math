import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O015.CircleSubdivision

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon
open Set Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.isJordanCurve_range_circle, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/CircleJordan.lean:9-19, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o107/x0268, commit 24ab385,
--     Submission/Obl/hs_surface_circle_intersection_reduction/NullCircleDisk.lean.
/-- A parametrized circle gives a Jordan curve by traversing the unit
interval once with the standard exponential parametrization. -/
theorem isJordanCurve_range_circle (c : C(Circle, Plane)) (hc : Function.Injective c) :
    IsJordanCurve (range c) := by
  let f : ℝ → Plane := fun t => c (Real.fourierChar t)
  refine ⟨f,⟨(c.continuous.comp Real.continuous_fourierChar).continuousOn,?_,?_⟩,?_⟩
  · apply congrArg c
    exact (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_marked_model.fourierChar_eq_iff 0 1).mpr ⟨-1, by norm_num⟩
  · intro s hs t ht eq
    obtain ⟨m,hm⟩ := (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_marked_model.fourierChar_eq_iff s t).mp (hc eq)
    have lo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith [hs.1,ht.2])
    have hi : m < (1 : ℤ) := by exact_mod_cast (show (m:ℝ) < 1 by linarith [hs.2,ht.1])
    have zero : m = 0 := by omega
    simpa [zero] using hm
  · ext x
    constructor
    · rintro ⟨t,_,rfl⟩
      exact ⟨Real.fourierChar t,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨t,ht⟩ := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_marked_model.exists_fourierChar_unit z
      exact ⟨t,t.property,congrArg c ht⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon
end
end
