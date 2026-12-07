import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.squareFlatten, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SquareFlattening.lean:9-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SquareFlattening.lean.
/-- Maximum and difference coordinates flatten the exterior of a square
near the part of its boundary facing the positive quadrant. -/
def squareFlatten (r : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (max p.1 p.2 - r, p.1 - p.2)
  invFun p := (p.1 + r + min p.2 0, p.1 + r + min (-p.2) 0)
  left_inv p := by
    rcases p with ⟨x, y⟩
    apply Prod.ext <;> dsimp
    all_goals simp only [max_def, min_def]
    all_goals split_ifs <;> linarith
  right_inv p := by
    rcases p with ⟨x, y⟩
    apply Prod.ext <;> dsimp
    all_goals simp only [max_def, min_def]
    all_goals split_ifs <;> linarith
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.squareFlatten_nonpos_iff, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SquareFlattening.lean:37-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SquareFlattening.lean.
theorem squareFlatten_nonpos_iff (r : ℝ) (p : ℝ × ℝ)
    (hx : -r < p.1) (hy : -r < p.2) :
    ‖p‖ ≤ r ↔ (squareFlatten r p).1 ≤ 0 := by
  change ‖p‖ ≤ r ↔ max p.1 p.2 - r ≤ 0
  rw [sub_nonpos]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
  exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨hx.le, h.1⟩, ⟨hy.le, h.2⟩⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.positiveCoordinate, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SquareFlattening.lean:45-47, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SquareFlattening.lean.
/-- Choose a sign change taking the specified real number to its absolute value. -/
def positiveCoordinate (a : ℝ) : ℝ ≃ₜ ℝ :=
  if 0 ≤ a then Homeomorph.refl ℝ else {
    toFun := fun x => -x
    invFun := fun x => -x
    left_inv := neg_neg
    right_inv := neg_neg
    continuous_toFun := continuous_neg
    continuous_invFun := continuous_neg }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.positiveCoordinate_apply, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SquareFlattening.lean:49-52, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SquareFlattening.lean.
theorem positiveCoordinate_apply (a : ℝ) : positiveCoordinate a a = |a| := by
  unfold positiveCoordinate
  split_ifs with ha
  · exact (abs_of_nonneg ha).symm
  · change -a = |a|
    exact (abs_of_neg (lt_of_not_ge ha)).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.positiveCoordinate_abs, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SquareFlattening.lean:54-55, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SquareFlattening.lean.
theorem positiveCoordinate_abs (a x : ℝ) : |positiveCoordinate a x| = |x| := by
  unfold positiveCoordinate
  split_ifs
  · rfl
  · change |-x| = |x|
    exact abs_neg x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.positiveQuadrantFrame, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SquareFlattening.lean:57-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SquareFlattening.lean.
def positiveQuadrantFrame (p : ℝ × ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (positiveCoordinate p.1).prodCongr (positiveCoordinate p.2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_filling_graph_extension.positiveQuadrantFrame_norm, obligation o073, Submission/Obl/hs_surface_filling_graph_extension/SquareFlattening.lean:60-62, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree's o054 branch x0132, SquareFlattening.lean.
theorem positiveQuadrantFrame_norm (p q : ℝ × ℝ) : ‖positiveQuadrantFrame p q‖ = ‖q‖ := by
  change max ‖positiveCoordinate p.1 q.1‖ ‖positiveCoordinate p.2 q.2‖ = max ‖q.1‖ ‖q.2‖
  simp only [Real.norm_eq_abs, positiveCoordinate_abs]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_surface_filling_graph_extension
end
end

end
