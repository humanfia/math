import Submission.Lib.K4HorizontalCoercivity.HorizontalCoercivity
import Submission.Lib.K4HorizontalCoercivity.HorizontalInterpolation

/-!
Adapted from: here:o107

Horizontal directional Hessians and transfer to a common base point.
The estimates involve only Hessians and therefore do not depend on an affine part.
-/

namespace Submission.Lib.K4HorizontalCoercivity

noncomputable section

/-- A horizontal direction of velocity v at q. -/
def horizontalVelocity (q : HorizontalBase) (v : ℝ) : HorizontalBase :=
  horizontalFieldX q + v • horizontalFieldZ q

theorem horizontalVelocity_eq (q : HorizontalBase) (v : ℝ) :
    horizontalVelocity q v = ![1, v, -q 1 + v * q 0] := by
  ext i
  fin_cases i <;> simp [horizontalVelocity, horizontalFieldX_eq, horizontalFieldZ_eq]

/-- The horizontal second directional derivative is exactly quadratic in velocity. -/
theorem horizontal_hessian_velocity (f : smoothSpace HorizontalBase) (q : HorizontalBase)
    (v : ℝ) :
    smoothHessian f q (horizontalVelocity q v) (horizontalVelocity q v) =
      smoothEval q (smoothHorizontalX (smoothHorizontalX f)) +
      smoothEval q (smoothHorizontalX (smoothHorizontalZ f) +
        smoothHorizontalZ (smoothHorizontalX f)) * v +
      smoothEval q (smoothHorizontalZ (smoothHorizontalZ f)) * v ^ 2 := by
  obtain ⟨hXX, hZZ, hXZ, _⟩ := smooth_horizontal_hessian_identities f q
  rw [hXX, hZZ, hXZ]
  simp only [horizontalVelocity, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [smoothHessian_symm f q (horizontalFieldZ q) (horizontalFieldX q)]
  ring

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Perturbing a direction costs the Hessian norm, with no gradient term. -/
theorem bilinear_diagonal_direction_error (B : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    |B u u - B v v| ≤ ‖B‖ * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  have heq : B u u - B v v = B (u - v) u + B v (u - v) := by
    simp only [map_sub, sub_apply]
    ring
  rw [heq]
  calc
    _ ≤ |B (u - v) u| + |B v (u - v)| := abs_add_le _ _
    _ ≤ ‖B‖ * ‖u - v‖ * ‖u‖ + ‖B‖ * ‖v‖ * ‖u - v‖ := by
      simpa only [Real.norm_eq_abs] using add_le_add (B.le_opNorm₂ (u - v) u)
        (B.le_opNorm₂ v (u - v))
    _ = _ := by ring

/-- Transfer a Hessian test between base points and nearby directions. -/
theorem bilinear_diagonal_transfer (B C : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    |B u u - C v v| ≤ ‖B - C‖ * ‖u‖ ^ 2 +
      ‖C‖ * ‖u - v‖ * (‖u‖ + ‖v‖) := by
  calc
    _ = |(B - C) u u + (C u u - C v v)| := by
      congr 1
      simp only [sub_apply]
      ring
    _ ≤ |(B - C) u u| + |C u u - C v v| := abs_add_le _ _
    _ ≤ ‖B - C‖ * ‖u‖ * ‖u‖ +
        ‖C‖ * ‖u - v‖ * (‖u‖ + ‖v‖) := by
      apply add_le_add
      · simpa only [Real.norm_eq_abs] using (B - C).le_opNorm₂ u u
      · exact bilinear_diagonal_direction_error C u v
    _ = _ := by ring

end Normed

/-- Three perturbed directional tests recover all horizontal Hessian coefficients.
The points of the tests may differ from the comparison point. -/
theorem horizontal_hessian_interpolation_of_transfer
    (f : smoothSpace HorizontalBase) (q : HorizontalBase) (p W : Fin 3 → HorizontalBase)
    (v : Fin 3 → ℝ) (K D L δ M : ℝ) (hK : 1 ≤ K)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hv : ∀ i, |v i| ≤ K) (hsep : ∀ i j, i ≠ j → K⁻¹ ≤ |v i - v j|)
    (hval : ∀ i, |smoothHessian f (p i) (W i) (W i)| ≤ D)
    (hH : ∀ i, ‖smoothHessian f (p i)‖ ≤ L)
    (hbase : ∀ i, ‖smoothHessian f q - smoothHessian f (p i)‖ ≤ L * δ)
    (hdir : ∀ i, ‖horizontalVelocity q (v i) - W i‖ ≤ δ)
    (hbound : ∀ i, ‖horizontalVelocity q (v i)‖ ≤ M ∧ ‖W i‖ ≤ M) :
    |smoothEval q (smoothHorizontalX (smoothHorizontalX f))| +
      |smoothEval q (smoothHorizontalX (smoothHorizontalZ f) +
        smoothHorizontalZ (smoothHorizontalX f))| +
      |smoothEval q (smoothHorizontalZ (smoothHorizontalZ f))| ≤
      32 * K ^ 4 * (D + L * δ * (M ^ 2 + 2 * M)) := by
  apply horizontal_quadratic_interpolation _ _ _ K _ hK (by positivity) v hv hsep
  intro i
  rw [← horizontal_hessian_velocity]
  have herr := bilinear_diagonal_transfer (smoothHessian f q) (smoothHessian f (p i))
    (horizontalVelocity q (v i)) (W i)
  have hnormsq : ‖horizontalVelocity q (v i)‖ ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hbound i).1 2
  have herr' : |smoothHessian f q (horizontalVelocity q (v i)) (horizontalVelocity q (v i)) -
      smoothHessian f (p i) (W i) (W i)| ≤ L * δ * (M ^ 2 + 2 * M) := by
    calc
      _ ≤ ‖smoothHessian f q - smoothHessian f (p i)‖ * ‖horizontalVelocity q (v i)‖ ^ 2 +
          ‖smoothHessian f (p i)‖ * ‖horizontalVelocity q (v i) - W i‖ *
            (‖horizontalVelocity q (v i)‖ + ‖W i‖) := herr
      _ ≤ (L * δ) * M ^ 2 + L * δ * (M + M) := by
        gcongr
        · exact hbase i
        · exact hH i
        · exact hdir i
        · exact (hbound i).1
        · exact (hbound i).2
      _ = _ := by ring
  calc
    _ ≤ |smoothHessian f q (horizontalVelocity q (v i)) (horizontalVelocity q (v i)) -
        smoothHessian f (p i) (W i) (W i)| + |smoothHessian f (p i) (W i) (W i)| :=
      by
        simpa only [sub_add_cancel] using abs_add_le
          (smoothHessian f q (horizontalVelocity q (v i)) (horizontalVelocity q (v i)) -
            smoothHessian f (p i) (W i) (W i))
          (smoothHessian f (p i) (W i) (W i))
    _ ≤ _ := by linarith [hval i]

end

end Submission.Lib.K4HorizontalCoercivity
