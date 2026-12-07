import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.lensM_ne
set_option linter.unusedVariables false

/-!
# `Submission.lensM_XL_nondegenerate`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensM_XL_nondegenerate`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensM_XL_nondegenerate/`
belong to this obligation.

The proof is the coordinate argument of the parent's Step 0/1.  From
`InsideTriangle B M C K` and `M = midpoint A B` the point `K` is a strictly
positive affine combination of the non-collinear points `A`, `B`, `C`; hence
`K ≠ A`.  The `B`-coefficient of `K` is nonzero, which (comparing affine
coefficients against the non-collinear triple `A`, `C`, `B`) shows that
`A`, `C`, `K` are not collinear, and by symmetry `A`, `K`, `C` are not
collinear.  Finally `InsideTriangle A K C L` writes `L` as a strictly positive
affine combination of `A`, `K`, `C` with nonzero `C`-coefficient, so `L` does
not lie on the line `A K`; since `A ≠ K`, the points `A`, `K`, `L` are not
collinear.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

theorem Submission.lensM_XL_nondegenerate : ∀ (A B C K L M : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → InsideTriangle B M C K → InsideTriangle A K C L → A ≠ K ∧ ¬ Collinear ℝ ({A, K, L} : Set Plane) := by
  intro A B C K L M hABC hM hK hL
  -- Step 0: `K` is a strictly positive affine combination of `A`, `B`, `C`.
  obtain ⟨aK, bK, cK, haK, hbK, hcK, hsumK, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  -- `K ≠ A` because the `B`-coefficient of `K` is nonzero.
  have hAK : A ≠ K :=
    ((Submission.Obl.lensM_ne.ne_vertices_of_pos_coeffs hABC haK hbK hcK hsumK hKrepr).1).symm
  -- `A`, `C`, `K` are not collinear: `K` has a nonzero `B`-coefficient.
  have hACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_swap hABC
  have hACK : ¬ Collinear ℝ ({A, C, K} : Set Plane) := by
    have hrepr : K = aK • A + cK • C + bK • B := by
      rw [hKrepr]
      module
    exact Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hACB
      (by linarith) (ne_of_gt hbK) hrepr
  have hAKC : ¬ Collinear ℝ ({A, K, C} : Set Plane) :=
    Submission.Obl.iso_angle_conv.not_collinear_swap hACK
  refine ⟨hAK, ?_⟩
  -- Step 1: `L` is a strictly positive affine combination of `A`, `K`, `C`
  -- with nonzero `C`-coefficient, hence off the line `A K`.
  obtain ⟨aL, bL, cL, haL, hbL, hcL, hsumL, hLrepr⟩ := hL
  exact Submission.Obl.iso_angle_conv.not_collinear_of_affine_comb hAKC hsumL
    (ne_of_gt hcL) hLrepr
