-- Adapted from this LOT tree, o064/x0160 at 021555a, SpinorSigns.lean.
-- Adapted from this LOT tree, o060/x0158 at 1236e5e, SpinorSigns.lean.
import Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.SpinorSpectrum

/-! # Complex linear rescaling to coefficients minus one, zero or one -/

noncomputable section
namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.SpinorSpectrum

private def radius (w : ℝ) := if w = 0 then 1 else Real.sqrt |w|

private theorem radius_pos (w : ℝ) : 0 < radius w := by
  unfold radius
  split_ifs with h
  · norm_num
  · exact Real.sqrt_pos.mpr (abs_pos.mpr h)

private def direction (w : ℝ) : ℝ := if w < 0 then -1 else if w = 0 then 0 else 1

private theorem normalized (w : ℝ) (z : ℂ) : direction w * ‖(radius w : ℂ) * z‖^2 = w * ‖z‖^2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radius_pos w),mul_pow]
  rcases lt_trichotomy w 0 with h|rfl|h
  · simp [direction,radius,h,h.ne,abs_of_neg h,Real.sq_sqrt (neg_nonneg.mpr h.le)]
  · simp [direction]
  · simp [direction,radius,h.ne',not_lt_of_ge h.le,abs_of_pos h,Real.sq_sqrt h.le]

private def scale {ι : Type*} (a : ι → ℝ) : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun z i := (radius (a i) : ℂ) * z i
  invFun z i := (radius (a i) : ℂ)⁻¹ * z i
  left_inv z := funext fun i => inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (radius_pos (a i)).ne') (z i)
  right_inv z := funext fun i => mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (radius_pos (a i)).ne') (z i)
  map_add' x y := funext fun i => mul_add _ (x i) (y i)
  map_smul' r z := funext fun i => mul_left_comm _ r (z i)

/-- Rescaling each complex coordinate by a positive real factor puts the
normal quadratic form in signed coordinates equivariantly, including zero modes. -/
theorem sign_coordinates {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ∃ (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (q : ι → ℝ), (∀ i, q i = -1 ∨ q i = 0 ∨ q i = 1) ∧
      (∀ z, (∑ i, w i * ‖z i‖^2) = ∑ i, q i * ‖e z i‖^2) := by
  refine ⟨scale w,fun i => direction (w i),fun i => ?_, fun z => ?_⟩
  · dsimp only [direction]
    split_ifs <;> simp
  · exact Finset.sum_congr rfl fun i _ => (normalized (w i) (z i)).symm

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.SpinorSpectrum
