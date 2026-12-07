import Submission.CM163JValue
import Submission.Round7All

set_option warningAsError false

noncomputable section

open Complex EisensteinSeries Function MatrixGroups ModularForm UpperHalfPlane
open scoped Manifold ModularForm MatrixGroups Topology

namespace CM163Certificate

local notation "D" => Derivative.normalizedDerivOfComplex
local notation "Jₘ" => _root_.modularJ

theorem round7_modularJ_eq (z : ℍ) : modularJ z = Jₘ z := rfl

theorem round7_s2_eq (z : ℍ) : s2 z = _root_.s2 z := rfl

theorem round7_modularJ_mdifferentiable : MDiff Jₘ := by
  unfold _root_.modularJ
  exact (E₄.holo'.pow 3).div
    ((E₄.holo'.pow 3).sub (E₆.holo'.pow 2))
    E4_cube_sub_E6_sq_ne_zero

/-- The denominator-free form of `D J = -J E₆/E₄`.  Unlike the
divided identity, it holds globally and can therefore be differentiated. -/
theorem round7_DJ_cross :
    (E₄ : ℍ → ℂ) * D Jₘ = -(Jₘ * (E₆ : ℍ → ℂ)) := by
  let A : ℍ → ℂ := (E₄ : ℍ → ℂ) ^ 3
  let P : ℍ → ℂ := (E₄ : ℍ → ℂ) ^ 3 - (E₆ : ℍ → ℂ) ^ 2
  have hA : MDiff A := E₄.holo'.pow 3
  have hP : MDiff P := (E₄.holo'.pow 3).sub (E₆.holo'.pow 2)
  have hP0 : ∀ z, P z ≠ 0 := E4_cube_sub_E6_sq_ne_zero
  ext z
  have hquot := congrFun (normalizedDerivOfComplex_div A P hA hP hP0) z
  have hDA := congrFun normalizedDeriv_E4_cube z
  have hDP := congrFun normalizedDeriv_E4_cube_sub_E6_sq z
  change E₄ z * D (A / P) z = -((A / P) z * E₆ z)
  rw [hquot, hDA, hDP]
  dsimp only [A, P]
  simp only [Pi.div_apply, Pi.pow_apply, Pi.sub_apply]
  field_simp [hP0 z]
  ring

theorem round7_D2J_cross (z : ℍ) :
    D (E₄ : ℍ → ℂ) z * D Jₘ z +
        E₄ z * D (D Jₘ) z =
      -(D Jₘ z * E₆ z + Jₘ z * D (E₆ : ℍ → ℂ) z) := by
  have h := congrArg D round7_DJ_cross
  rw [Derivative.normalizedDerivOfComplex_mul
      (E₄ : ℍ → ℂ) (D Jₘ) E₄.holo'
      (Derivative.normalizedDerivOfComplex_mdifferentiable
        round7_modularJ_mdifferentiable),
    Derivative.normalizedDerivOfComplex_neg
      (Jₘ * (E₆ : ℍ → ℂ))
      (round7_modularJ_mdifferentiable.mul E₆.holo'),
    Derivative.normalizedDerivOfComplex_mul Jₘ (E₆ : ℍ → ℂ)
      round7_modularJ_mdifferentiable E₆.holo'] at h
  exact congrFun h z

theorem round7_DJ_ne_zero {z : ℍ} (hz : 5 / 4 < z.im) :
    D Jₘ z ≠ 0 := by
  rw [normalizedDeriv_modularJ hz]
  exact div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (modularJ_ne_zero_on_high_half_plane hz))
      (E6_ne_zero_on_high_half_plane hz))
    (E4_ne_zero_on_high_half_plane hz)

/-- A differential expression for Milla's coefficient.  It is deliberately
stated before any CM specialization: only the Ramanujan differential
identities and the exact `J` normalization enter. -/
theorem one_sub_s2_div_six_eq_curvature {z : ℍ}
    (hz : 5 / 4 < z.im) :
    (1 - _root_.s2 z) / 6 =
      Jₘ z * D (D Jₘ) z / (D Jₘ z) ^ 2 - 1 / 2 -
        Jₘ z / (2 * (Jₘ z - 1)) -
          Jₘ z /
            (2 * ((Real.pi * z.im : ℝ) : ℂ) * D Jₘ z) := by
  have h4 := E4_ne_zero_on_high_half_plane hz
  have h6 := E6_ne_zero_on_high_half_plane hz
  have hP := E4_cube_sub_E6_sq_ne_zero z
  have hJ := modularJ_ne_zero_on_high_half_plane hz
  have hJ1 := modularJ_sub_one_ne_zero_on_high_half_plane hz
  have hD := round7_DJ_ne_zero hz
  have hpireal : Real.pi * z.im ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero z.im_pos.ne'
  have hpi : ((Real.pi * z.im : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpireal
  have hfirst := congrFun round7_DJ_cross z
  have hsecond := round7_D2J_cross z
  simp only [Pi.mul_apply, Pi.neg_apply] at hfirst
  rw [congrFun ramanujan_E4 z, congrFun ramanujan_E6 z] at hsecond
  have hDJval :
      D Jₘ z = -(Jₘ z * E₆ z) / E₄ z := by
    field_simp [h4]
    simpa [mul_comm] using hfirst
  have hD2val :
      D (D Jₘ) z =
        (-(D Jₘ z * E₆ z +
              Jₘ z * ((E2 z * E₆ z - E₄ z ^ 2) / 2)) -
            ((E2 z * E₄ z - E₆ z) / 3) * D Jₘ z) /
          E₄ z := by
    field_simp [h4]
    ring_nf at hsecond ⊢
    linear_combination 6 * hsecond
  unfold _root_.s2 _root_.E2star
  rw [hD2val, hDJval]
  unfold _root_.modularJ
  field_simp [h4, h6, hP, hpi]
  ring

end CM163Certificate
