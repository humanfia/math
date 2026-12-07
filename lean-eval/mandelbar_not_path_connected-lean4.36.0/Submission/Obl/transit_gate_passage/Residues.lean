import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.LogEstimates

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Split fixed points and the logarithmic coordinate

The two residues are handled together. The only estimate on the analytic unit
needed in the one-step bound is the error of affine interpolation of its reciprocal.
-/

open Complex

namespace Submission.Obl.transit_gate_passage

/-- A map with specified fixed points and a remaining factor `Q`. -/
def splitMap (Q : ℂ → ℂ) (s t w : ℂ) : ℂ := w + (w - s) * (w - t) * Q w

/-- The affine interpolant of a reciprocal unit at the two fixed points. -/
noncomputable def reciprocalInterpolant (Rs Rt s t w : ℂ) : ℂ :=
  ((w - t) * Rs - (w - s) * Rt) / (s - t)

/-- The logarithmic residue, including the half-unit discretization correction. -/
noncomputable def residueWeight (lam : ℂ) : ℂ := 1 / (lam - 1) + 1 / 2

/-- The change of the two logarithmic terms over one iterate. -/
noncomputable def residueStep (s t Rs Rt q w : ℂ) : ℂ :=
  (Rs / (s - t) + 1 / 2) * Complex.log (1 + (w - t) * q) +
    (-Rt / (s - t) + 1 / 2) * Complex.log (1 + (w - s) * q)

theorem splitMap_fixed_left (Q : ℂ → ℂ) (s t : ℂ) : splitMap Q s t s = s := by
  simp [splitMap]

theorem splitMap_fixed_right (Q : ℂ → ℂ) (s t : ℂ) : splitMap Q s t t = t := by
  simp [splitMap]

theorem splitMap_sub_left (Q : ℂ → ℂ) (s t w : ℂ) :
    splitMap Q s t w - s = (w - s) * (1 + (w - t) * Q w) := by
  unfold splitMap
  ring

theorem splitMap_sub_right (Q : ℂ → ℂ) (s t w : ℂ) :
    splitMap Q s t w - t = (w - t) * (1 + (w - s) * Q w) := by
  unfold splitMap
  ring

theorem hasDerivAt_splitMap {Q : ℂ → ℂ} {Q' s t w : ℂ} (hQ : HasDerivAt Q Q' w) :
    HasDerivAt (splitMap Q s t)
      (1 + (w - s) * (w - t) * Q' + (2 * w - s - t) * Q w) w := by
  convert (hasDerivAt_id' w).add
    ((((hasDerivAt_id' w).sub_const s).mul ((hasDerivAt_id' w).sub_const t)).mul hQ) using 1
  · rfl
  · dsimp
    ring

theorem deriv_splitMap_left {Q : ℂ → ℂ} {s t : ℂ} (hQ : DifferentiableAt ℂ Q s) :
    deriv (splitMap Q s t) s = 1 + (s - t) * Q s := by
  convert (hasDerivAt_splitMap (s := s) (t := t) hQ.hasDerivAt).deriv using 1
  ring

theorem deriv_splitMap_right {Q : ℂ → ℂ} {s t : ℂ} (hQ : DifferentiableAt ℂ Q t) :
    deriv (splitMap Q s t) t = 1 - (s - t) * Q t := by
  convert (hasDerivAt_splitMap (s := s) (t := t) hQ.hasDerivAt).deriv using 1
  ring

theorem residueWeight_left {Q : ℂ → ℂ} {s t : ℂ} (hQ : DifferentiableAt ℂ Q s) :
    residueWeight (deriv (splitMap Q s t) s) = (Q s)⁻¹ / (s - t) + 1 / 2 := by
  rw [residueWeight, deriv_splitMap_left hQ]
  simp [mul_inv_rev, div_eq_mul_inv]

theorem residueWeight_right {Q : ℂ → ℂ} {s t : ℂ} (hQ : DifferentiableAt ℂ Q t) :
    residueWeight (deriv (splitMap Q s t) t) = -(Q t)⁻¹ / (s - t) + 1 / 2 := by
  rw [residueWeight, deriv_splitMap_right hQ]
  have : 1 - (s - t) * Q t - 1 = -((s - t) * Q t) := by ring
  rw [this]
  simp [mul_inv_rev, div_eq_mul_inv]

theorem residueWeight_sum {Q : ℂ → ℂ} {s t : ℂ}
    (hs : DifferentiableAt ℂ Q s) (ht : DifferentiableAt ℂ Q t) :
    residueWeight (deriv (splitMap Q s t) s) + residueWeight (deriv (splitMap Q s t) t) =
      1 + ((Q s)⁻¹ - (Q t)⁻¹) / (s - t) := by
  rw [residueWeight_left hs, residueWeight_right ht]
  ring

/-- The derivative of the two logarithmic singularities, with their pole cancellation explicit. -/
theorem residue_derivative_identity {s t w Rs Rt : ℂ} (hst : s ≠ t)
    (hws : w ≠ s) (hwt : w ≠ t) :
    (Rs / (s - t) + 1 / 2) / (w - s) + (-Rt / (s - t) + 1 / 2) / (w - t) =
      (reciprocalInterpolant Rs Rt s t w + (w - (s + t) / 2)) / ((w - s) * (w - t)) := by
  have hd := sub_ne_zero.mpr hst
  have hs := sub_ne_zero.mpr hws
  have ht := sub_ne_zero.mpr hwt
  unfold reciprocalInterpolant
  field_simp
  ring

/-- Separating the universal quadratic model from variation of the analytic unit. -/
theorem residueStep_decomposition {s t Rs Rt q w : ℂ} (hst : s ≠ t) (hq : q ≠ 0) :
    residueStep s t Rs Rt q w =
      (Complex.log (1 + (w - t) * q) - Complex.log (1 + (w - s) * q)) /
        ((w - t) * q - (w - s) * q) +
      (Complex.log (1 + (w - t) * q) + Complex.log (1 + (w - s) * q)) / 2 +
      (q * reciprocalInterpolant Rs Rt s t w - 1) *
        ((Complex.log (1 + (w - t) * q) - Complex.log (1 + (w - s) * q)) /
          ((w - t) * q - (w - s) * q)) +
      (Rs - Rt) / (s - t) *
        (((w - t) * q * Complex.log (1 + (w - s) * q) -
            (w - s) * q * Complex.log (1 + (w - t) * q)) /
          ((w - t) * q - (w - s) * q)) := by
  have hd : s - t ≠ 0 := sub_ne_zero.mpr hst
  have heq : (w - t) * q - (w - s) * q = (s - t) * q := by ring
  unfold residueStep reciprocalInterpolant
  rw [heq]
  field_simp
  ring

/-- Uniform quadratic one-step error from interpolation bounds on the reciprocal unit. -/
theorem norm_residueStep_sub_one_le {s t Rs Rt q w : ℂ} {r E B : ℝ}
    (hst : s ≠ t) (hq : q ≠ 0) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hx : ‖(w - t) * q‖ ≤ r) (hy : ‖(w - s) * q‖ ≤ r)
    (hE : ‖q * reciprocalInterpolant Rs Rt s t w - 1‖ ≤ E * r ^ 2)
    (hB : ‖(Rs - Rt) / (s - t)‖ ≤ B) :
    ‖residueStep s t Rs Rt q w - 1‖ ≤ (3 + 2 * E + 3 * B) * r ^ 2 := by
  have hxy : (w - t) * q ≠ (w - s) * q := by
    intro heq
    have := mul_right_cancel₀ hq heq
    exact hst (by linear_combination this)
  have h₁ := norm_corrected_log_divided_difference_sub_one_le hr hr' hx hy hxy
  have h₂ := norm_log_divided_difference_le (hx.trans hr') (hy.trans hr') hxy
  have h₃ := norm_cross_log_divided_difference_le hr hr' hx hy hxy
  have hEn : 0 ≤ E * r ^ 2 := (norm_nonneg _).trans hE
  have hBn : 0 ≤ B := (norm_nonneg _).trans hB
  rw [residueStep_decomposition hst hq]
  have hid : ∀ a b c : ℂ, a + b + c - 1 = (a - 1) + b + c := by intros; ring
  rw [hid]
  calc _ ≤
      ‖(Complex.log (1 + (w - t) * q) - Complex.log (1 + (w - s) * q)) /
        ((w - t) * q - (w - s) * q) +
        (Complex.log (1 + (w - t) * q) + Complex.log (1 + (w - s) * q)) / 2 - 1‖ +
      ‖(q * reciprocalInterpolant Rs Rt s t w - 1) *
        ((Complex.log (1 + (w - t) * q) - Complex.log (1 + (w - s) * q)) /
          ((w - t) * q - (w - s) * q))‖ +
      ‖(Rs - Rt) / (s - t) *
        (((w - t) * q * Complex.log (1 + (w - s) * q) -
            (w - s) * q * Complex.log (1 + (w - t) * q)) /
          ((w - t) * q - (w - s) * q))‖ := norm_add₃_le
    _ ≤ 3 * r ^ 2 + (E * r ^ 2) * 2 + B * (3 * r ^ 2) := by
      apply add_le_add
      · apply add_le_add h₁
        rw [norm_mul]
        exact mul_le_mul hE h₂ (norm_nonneg _) hEn
      · rw [norm_mul]
        exact mul_le_mul hB h₃ (norm_nonneg _) hBn
    _ = (3 + 2 * E + 3 * B) * r ^ 2 := by ring

end Submission.Obl.transit_gate_passage
