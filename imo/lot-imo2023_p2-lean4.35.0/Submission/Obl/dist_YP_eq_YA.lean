import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.dist_YP_eq_YA`

If `A` and `P` are equidistant from the centre `O` of a sphere, `AP` is perpendicular to `DP`
and `Y` lies on the line through `O` and the midpoint `N` of `AD`, then `YP = YA`.

The proof is a vector computation with origin `P`.  Write `a = A -ᵥ P`, `d = D -ᵥ P` and
`c = O -ᵥ P`.  Since `A` and `P` are equidistant from `O`, we have `‖a - c‖ = ‖-c‖`, hence
`⟪a, a⟫ = 2⟪c, a⟫`.  Together with `⟪a, d⟫ = 0` this gives `⟪N -ᵥ O, a⟫ = 0`.  As `Y` lies on
the line `ON`, also `⟪Y -ᵥ O, a⟫ = 0`, so `⟪Y -ᵥ P, a⟫ = ⟪c, a⟫ = ⟪a, a⟫ / 2`.  Expanding
`⟪Y -ᵥ A, Y -ᵥ A⟫ = ⟪Y -ᵥ P - a, Y -ᵥ P - a⟫` then yields the claim.
-/

namespace Submission.Obl.dist_YP_eq_YA

open scoped InnerProductSpace

variable {V : Type*} {Pt : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MetricSpace Pt] [NormedAddTorsor V Pt]

/-- Expansion of `⟪x - y, x - y⟫` in a real inner product space. -/
theorem inner_sub_sub_self (x y : V) :
    inner ℝ (x - y) (x - y) = inner ℝ x x - 2 * inner ℝ x y + inner ℝ y y := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]
  ring

/-- If `A` and `P` are equidistant from `O`, the projection of `O -ᵥ P` on `A -ᵥ P` is half
of `A -ᵥ P`. -/
theorem inner_vsub_center_half (A P O : Pt) (h : dist A O = dist P O) :
    inner ℝ (O -ᵥ P) (A -ᵥ P) = inner ℝ (A -ᵥ P) (A -ᵥ P) / 2 := by
  have hnorm : ‖A -ᵥ O‖ = ‖P -ᵥ O‖ := by
    rw [← dist_eq_norm_vsub V A O, ← dist_eq_norm_vsub V P O]
    exact h
  have hsq : inner ℝ (A -ᵥ O) (A -ᵥ O) = inner ℝ (P -ᵥ O) (P -ᵥ O) := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
  rw [show A -ᵥ O = (A -ᵥ P) - (O -ᵥ P) from (vsub_sub_vsub_cancel_right A O P).symm,
      show P -ᵥ O = -(O -ᵥ P) from (neg_vsub_eq_vsub_rev O P).symm,
      inner_sub_sub_self, inner_neg_neg] at hsq
  have h2 : inner ℝ (A -ᵥ P) (A -ᵥ P) = 2 * inner ℝ (A -ᵥ P) (O -ᵥ P) := by linarith
  rw [h2, real_inner_comm (A -ᵥ P) (O -ᵥ P)]
  ring

/-- If `A` and `P` are equidistant from `O` and `AD ⊥ DP`, then the vector from `O` to the
midpoint of `AD` is orthogonal to `AP`. -/
theorem inner_midpoint_vsub_center (A D P O : Pt) (h : dist A O = dist P O)
    (hperp : inner ℝ (A -ᵥ P) (D -ᵥ P) = 0) :
    inner ℝ (midpoint ℝ A D -ᵥ O) (A -ᵥ P) = 0 := by
  have haa := inner_vsub_center_half A P O h
  have hAO : inner ℝ (A -ᵥ O) (A -ᵥ P)
      = inner ℝ (A -ᵥ P) (A -ᵥ P) - inner ℝ (O -ᵥ P) (A -ᵥ P) := by
    rw [show A -ᵥ O = (A -ᵥ P) - (O -ᵥ P) from (vsub_sub_vsub_cancel_right A O P).symm,
        inner_sub_left]
  have hDO : inner ℝ (D -ᵥ O) (A -ᵥ P) = - inner ℝ (O -ᵥ P) (A -ᵥ P) := by
    rw [show D -ᵥ O = (D -ᵥ P) - (O -ᵥ P) from (vsub_sub_vsub_cancel_right D O P).symm,
        inner_sub_left]
    rw [real_inner_comm (A -ᵥ P) (D -ᵥ P), hperp, zero_sub]
  have hsum : inner ℝ ((A -ᵥ O) + (D -ᵥ O)) (A -ᵥ P) = 0 := by
    rw [inner_add_left, hAO, hDO]
    linarith
  rw [midpoint_vsub, ← smul_add, real_inner_smul_left, hsum, mul_zero]

end Submission.Obl.dist_YP_eq_YA

theorem Submission.dist_YP_eq_YA : ∀ (V : Type*) (Pt : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] (A D P Y : Pt) (Ω : EuclideanGeometry.Sphere Pt), dist A Ω.center = dist P Ω.center → inner ℝ (A -ᵥ P) (D -ᵥ P) = 0 → Y ∈ line[ℝ, Ω.center, midpoint ℝ A D] → inner ℝ (Y -ᵥ P) (Y -ᵥ P) = inner ℝ (Y -ᵥ A) (Y -ᵥ A) := by
  intro V Pt _ _ _ _ A D P Y Ω hdist hperp hline
  have hmid : inner ℝ (midpoint ℝ A D -ᵥ Ω.center) (A -ᵥ P) = 0 :=
    Submission.Obl.dist_YP_eq_YA.inner_midpoint_vsub_center A D P Ω.center hdist hperp
  obtain ⟨r, hr⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ) (p₁ := Ω.center)
      (p₂ := midpoint ℝ A D) (v := Y -ᵥ Ω.center)).mp (by simpa using hline)
  have hY0 : inner ℝ (Y -ᵥ Ω.center) (A -ᵥ P) = 0 := by
    rw [← hr, real_inner_smul_left, hmid, mul_zero]
  have hya : inner ℝ (Y -ᵥ P) (A -ᵥ P) = inner ℝ (A -ᵥ P) (A -ᵥ P) / 2 := by
    have hsplit : Y -ᵥ P = (Y -ᵥ Ω.center) + (Ω.center -ᵥ P) :=
      (vsub_add_vsub_cancel Y Ω.center P).symm
    rw [hsplit, inner_add_left, hY0, zero_add]
    exact Submission.Obl.dist_YP_eq_YA.inner_vsub_center_half A P Ω.center hdist
  have hYa : Y -ᵥ A = Y -ᵥ P - (A -ᵥ P) :=
    (vsub_sub_vsub_cancel_right Y A P).symm
  rw [hYa, Submission.Obl.dist_YP_eq_YA.inner_sub_sub_self, hya]
  ring
