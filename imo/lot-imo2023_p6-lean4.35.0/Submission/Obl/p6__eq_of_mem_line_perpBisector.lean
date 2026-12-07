import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6.eq_of_mem_line_perpBisector`

If `A ≠ C` and two points `X`, `B₁` both lie on the perpendicular bisector of `AC` and
`X` lies on the line through `C` and `B₁`, then `X = B₁`.

Indeed, if `X ≠ B₁` the line through `B₁` and `X` is the line through `C` and `B₁`, and
both `B₁` and `X` lie on the perpendicular bisector of `AC`, which is an affine
subspace, so `C` lies on it too; but `C ∈ perpBisector A C` forces `A = C`.
-/

theorem Submission.p6.eq_of_mem_line_perpBisector : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (A C B₁ X : P), A ≠ C → X ∈ affineSpan ℝ ({C, B₁} : Set P) → X ∈ AffineSubspace.perpBisector A C → B₁ ∈ AffineSubspace.perpBisector A C → X = B₁ := by
  intro V P _ _ _ _ A C B₁ X hAC hX hXp hBp
  by_contra hne
  -- If `X ≠ B₁`, the line through `B₁` and `X` is the line through `C` and `B₁`.
  have hline : affineSpan ℝ ({B₁, X} : Set P) = affineSpan ℝ ({C, B₁} : Set P) :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (p₃ := C) (p₄ := B₁)
      (right_mem_affineSpan_pair ℝ C B₁) hX (Ne.symm hne)
  -- Both `B₁` and `X` lie on the perpendicular bisector, hence so does the whole line,
  -- in particular `C`.
  have hle : affineSpan ℝ ({B₁, X} : Set P) ≤ AffineSubspace.perpBisector A C :=
    affineSpan_pair_le_of_mem_of_mem hBp hXp
  have hC : C ∈ AffineSubspace.perpBisector A C :=
    hle (hline.symm ▸ left_mem_affineSpan_pair ℝ C B₁)
  exact hAC (AffineSubspace.right_mem_perpBisector.mp hC)
