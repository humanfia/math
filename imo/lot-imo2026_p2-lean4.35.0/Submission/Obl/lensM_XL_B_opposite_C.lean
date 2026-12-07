import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
set_option linter.unusedVariables false

/-!
# `Submission.lensM_XL_B_opposite_C`

If `M` is the midpoint of `A B` and `K` lies strictly inside the triangle
`B M C`, then `B` and `C` lie strictly on opposite sides of the line `A K`.

The proof is the barycentric one.  From `InsideTriangle B M C K` and
`M = midpoint A B` the point `K` is a strictly positive affine combination
`K = a • A + b • B + c • C` of the non-collinear points `A, B, C`
(`Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint`).  Solving
for `B` gives
`B = -(a/b) • A + (1/b) • K - (c/b) • C`,
so with respect to the simplex `(A, K, C)` the point `B` has `C`-coordinate
`-c/b < 0`, while `C` itself has `C`-coordinate `1 > 0`.  The `C`-coordinate
sign determines the side of the face opposite `C`, which is `line(A, K)`;
this is the point form of the simplex side criterion
(`Affine.Simplex.sOppSide_affineSpan_faceOpposite_point_right_iff`).
-/

open EuclideanGeometry

namespace Submission.Obl.lensM_XL_B_opposite_C

open Submission.Obl.iso_angle_conv

/-- If `K` has strictly positive barycentric coordinates with respect to the
non-collinear points `A`, `B`, `C`, then `B` and `C` are strictly on opposite
sides of the line `A K`. -/
lemma sOppSide_of_pos_coeffs {A B C K : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = 1) (hK : K = a • A + b • B + c • C) :
    (affineSpan ℝ ({A, K} : Set Plane)).SOppSide B C := by
  have hbne : b ≠ 0 := ne_of_gt hb
  -- `A`, `K`, `C` are not collinear
  have hACB : ¬ Collinear ℝ ({A, C, B} : Set Plane) := not_collinear_swap hABC
  have hK' : K = a • A + c • C + b • B := by rw [hK]; module
  have hncolACK : ¬ Collinear ℝ ({A, C, K} : Set Plane) :=
    not_collinear_of_affine_comb hACB (by linarith) hbne hK'
  have hncol : ¬ Collinear ℝ ({A, K, C} : Set Plane) := by
    have heq : ({A, K, C} : Set Plane) = {A, C, K} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [heq]
  -- the simplex `A K C`
  have hind : AffineIndependent ℝ ![A, K, C] :=
    affineIndependent_iff_not_collinear_set.mpr hncol
  let T : Affine.Simplex ℝ Plane 2 := ⟨![A, K, C], hind⟩
  -- barycentric coordinates of `B` with respect to `(A, K, C)`
  let w : Fin 3 → ℝ := ![-(a / b), 1 / b, -(c / b)]
  have hw : ∑ i : Fin 3, w i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    field_simp
    linarith
  have hwB : Finset.univ.affineCombination ℝ T.points w = B := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ T.points w hw]
    have hTpts : T.points = ![A, K, C] := rfl
    rw [hTpts]
    rw [Fin.sum_univ_three]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    have hbB : b • B = K - a • A - c • C := by rw [hK]; module
    calc -(a / b) • A + (1 / b) • K + -(c / b) • C
        = (1 / b) • (K - a • A - c • C) := by module
      _ = (1 / b) • (b • B) := by rw [hbB]
      _ = B := by
        rw [smul_smul]
        have h1 : (1 / b) * b = 1 := by field_simp
        rw [h1, one_smul]
  -- the simplex side criterion, in point form
  have hkey := Affine.Simplex.sOppSide_affineSpan_faceOpposite_point_right_iff
    (s := T) (w := w) hw (i := (2 : Fin 3))
  rw [hwB] at hkey
  have hT2 : T.points (2 : Fin 3) = C := rfl
  rw [hT2] at hkey
  have hrange : Set.range (T.faceOpposite (2 : Fin 3)).points = ({A, K} : Set Plane) := by
    rw [Affine.Simplex.range_faceOpposite_points]
    have hcompl : ({2}ᶜ : Set (Fin 3)) = ({0, 1} : Set (Fin 3)) := by
      ext i; fin_cases i <;> simp
    rw [hcompl, Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [hrange] at hkey
  rw [hkey]
  have hw2 : w 2 = -(c / b) := by simp [w]
  rw [hw2]
  have hp : 0 < c / b := div_pos hc hb
  linarith

end Submission.Obl.lensM_XL_B_opposite_C

open Submission.Obl.lensM_XL_B_opposite_C

theorem Submission.lensM_XL_B_opposite_C : ∀ (A B C K M : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → InsideTriangle B M C K → (affineSpan ℝ ({A, K} : Set Plane)).SOppSide B C := by
  intro A B C K M hABC hM hK
  obtain ⟨a, b, c, ha, hb, hc, hsum, hKrepr⟩ :=
    Submission.Obl.iso_angle_conv.insideTriangle_of_inside_midpoint hM hK
  exact sOppSide_of_pos_coeffs hABC ha hb hc hsum hKrepr
