import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_marked_model
open Set

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_marked_model.fourierChar_eq_iff, obligation o015, Submission/Obl/hs_surface_marked_model/CircleSubdivision.lean:11-18, lib 73afa41051ce.
theorem fourierChar_eq_iff (s t : ℝ) :
    Real.fourierChar s = Real.fourierChar t ↔ ∃ m : ℤ, s = t + m := by
  rw [Real.fourierChar_apply', Real.fourierChar_apply', Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by nlinarith [Real.pi_pos]⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_marked_model.exists_fourierChar_unit, obligation o015, Submission/Obl/hs_surface_marked_model/CircleSubdivision.lean:37-48, lib 73afa41051ce.
theorem exists_fourierChar_unit (z : Circle) :
    ∃ t : unitInterval, Real.fourierChar t = z := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  let t : unitInterval := ⟨Int.fract (a / (2 * Real.pi)),
    Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨t, ?_⟩
  rw [Real.fourierChar_apply', Circle.exp_eq_exp]
  refine ⟨-⌊a / (2 * Real.pi)⌋, ?_⟩
  change 2 * Real.pi * (a / (2 * Real.pi) - (⌊a / (2 * Real.pi)⌋ : ℝ)) = _
  push_cast
  field_simp
  ring

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_marked_model
end
end
