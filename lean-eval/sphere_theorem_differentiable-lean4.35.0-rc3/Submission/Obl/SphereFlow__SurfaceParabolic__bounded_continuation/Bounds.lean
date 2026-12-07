import Mathlib

/-!
# Elementary estimates for the logarithmic-diffusion change of variables

A C0 bound on `w` puts `exp (2w)` and the diffusion coefficient `exp (-2w)`
in the same compact positive interval. The transformed time derivative has a
linear source term. These facts precede the parabolic regularity estimates.
-/

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

/-- The range bounds used to make logarithmic diffusion uniformly parabolic. -/
theorem exp_bounds_of_abs_le {z C : ℝ} (hz : |z| ≤ C) :
    Real.exp (-2 * C) ≤ Real.exp (2 * z) ∧ Real.exp (2 * z) ≤ Real.exp (2 * C) ∧
    Real.exp (-2 * C) ≤ Real.exp (-2 * z) ∧ Real.exp (-2 * z) ≤ Real.exp (2 * C) := by
  obtain ⟨hzl, hzu⟩ := abs_le.mp hz
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith),
    Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- The scalar equation after exponentiating the conformal factor. -/
theorem hasDerivAt_exp_two_mul {f : ℝ → ℝ} {t k L K : ℝ}
    (hf : HasDerivAt f (k + Real.exp (-2 * f t) * (L - K)) t) :
    HasDerivAt (fun s => Real.exp (2 * f s))
      (2 * k * Real.exp (2 * f t) + 2 * L - 2 * K) t := by
  refine (hf.const_mul 2).exp.congr_deriv ?_
  have he : Real.exp (2 * f t) * Real.exp (-2 * f t) = 1 := by
    rw [← Real.exp_add, show 2 * f t + -2 * f t = 0 by ring, Real.exp_zero]
  linear_combination 2 * (L - K) * he

/-- Uniform control of the transformed zeroth-order source. -/
theorem exp_source_bound {z C k K B : ℝ} (hz : |z| ≤ C) (hK : |K| ≤ B) :
    |2 * k * Real.exp (2 * z) - 2 * K| ≤ 2 * |k| * Real.exp (2 * C) + 2 * B := by
  calc
    |2 * k * Real.exp (2 * z) - 2 * K|
        ≤ |2 * k * Real.exp (2 * z)| + |2 * K| := abs_sub _ _
    _ = 2 * |k| * Real.exp (2 * z) + 2 * |K| := by
      simp only [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |k| * Real.exp (2 * C) + 2 * B := by
      gcongr
      exact (abs_le.mp hz).2

/-- A bounded conformal factor supplies positive uniform lower and upper
bounds for both `h = exp (2w)` and its reciprocal. -/
theorem uniform_parabolic_bounds {M : Type*} {T : WithTop ℝ} {w : ℝ → M → ℝ}
    (hb : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ∀ x : M, |w t x| ≤ C) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → ∀ x : M,
        lo ≤ Real.exp (2 * w t x) ∧ Real.exp (2 * w t x) ≤ hi ∧
        lo ≤ Real.exp (-2 * w t x) ∧ Real.exp (-2 * w t x) ≤ hi := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨Real.exp (-2 * C), Real.exp (2 * C), Real.exp_pos _, Real.exp_pos _,
    fun t ht htT x => exp_bounds_of_abs_le (hC t ht htT x)⟩

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
