import Submission.Obl.Root.HessianTaylor
import Submission.Obl.Entropy__smooth_approximation.Tails

open Set MeasureTheory
open scoped ContDiff

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Positive Hessian bounds yield a global quadratic lower envelope. -/
theorem quadratic_lower_envelope {V : E → ℝ} (hV : SmoothPotential V) :
    ∃ a B : ℝ, 0 < a ∧ ∀ x : E, a * ‖x‖^2 - B ≤ V x := by
  obtain ⟨hVs, c, C, hc, _, hess⟩ := hV
  let L := fderiv ℝ V 0
  refine ⟨c / 4, ‖L‖^2 / c - V 0, by positivity, ?_⟩
  intro x
  have h := HessianTaylor.quadratic_lower
    (hVs.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
    (fun x v => (hess x v).1) 0 x
  simp only [zero_add] at h
  have hlin : -‖L‖ * ‖x‖ ≤ L x := by
    have ht := L.le_opNorm x
    rw [Real.norm_eq_abs] at ht
    linarith [(abs_le.mp ht).1]
  have hyoung : ‖L‖ * ‖x‖ - c / 4 * ‖x‖^2 ≤ ‖L‖^2 / c := by
    apply (le_div_iff₀ hc).2
    nlinarith [sq_nonneg (c * ‖x‖ - 2 * ‖L‖)]
  change V 0 + L x + c / 2 * ‖x‖^2 ≤ V x at h
  linarith

lemma integrable_exp_neg_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a * ‖x‖^2)) volume := by
  apply ((integrable_exp_neg_norm (m := m) ha).const_mul (Real.exp (a / 4))).mono'
    (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha.le (sq_nonneg (‖x‖ - 1 / 2))]

/-- A quadratic lower envelope gives a positive exponential moment of the squared norm. -/
theorem integrable_exp_sq_of_quadratic_lower {V : E → ℝ} (hV : Continuous V)
    {a B : ℝ} (ha : 0 < a) (hb : ∀ x : E, a * ‖x‖^2 - B ≤ V x) :
    Integrable (fun x : E => Real.exp ((a / 2) * ‖x‖^2))
      (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) := by
  apply (integrable_withDensity_iff_integrable_smul₀'
    (show AEMeasurable (fun x : E => ENNReal.ofReal (Real.exp (-V x))) volume by fun_prop)
    (by simp)).2
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  apply ((integrable_exp_neg_norm_sq (m := m) (half_pos ha)).const_mul (Real.exp B)).mono'
    (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [hb x]

/-- An exponential squared-norm moment supplies an explicit Gaussian tail bound. -/
theorem gaussian_tail_of_exponential_moment {ν : Measure E} {a : ℝ} (ha : 0 < a)
    (hi : Integrable (fun x : E => Real.exp (a * ‖x‖^2)) ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      ν.real {x : E | r ≤ ‖x‖} ≤ C * Real.exp (-a * r^2) := by
  let M := ∫ x : E, Real.exp (a * ‖x‖^2) ∂ν
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro r hr
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x : E => (Real.exp_pos (a * ‖x‖^2)).le) hi
    (Real.exp (a * r^2))
  have he : {x : E | Real.exp (a * r^2) ≤ Real.exp (a * ‖x‖^2)} =
      {x : E | r ≤ ‖x‖} := by
    ext x
    simp only [mem_setOf_eq, Real.exp_le_exp, mul_le_mul_iff_right₀ ha]
    exact sq_le_sq₀ hr (norm_nonneg x)
  rw [he] at hm
  have hbound : ν.real {x : E | r ≤ ‖x‖} ≤ M * Real.exp (-a * r^2) := by
    have hm' : ν.real {x : E | r ≤ ‖x‖} ≤ M / Real.exp (a * r^2) :=
      (le_div_iff₀ (Real.exp_pos (a * r^2))).mpr (by simpa only [mul_comm] using hm)
    simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using hm'
  exact hbound.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self M).trans (by linarith)) (Real.exp_pos _).le)

/-- The target of every regular potential has a Gaussian norm-tail bound. -/
theorem regular_density_gaussian_tail {V : E → ℝ} (hV : Regular V) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      (volume.withDensity (fun x => ENNReal.ofReal (density V x))).real
        {x : E | r ≤ ‖x‖} ≤ C * Real.exp (-a * r^2) := by
  obtain ⟨a, B, ha, hb⟩ := quadratic_lower_envelope hV.1
  obtain ⟨C, hC, ht⟩ := gaussian_tail_of_exponential_moment (half_pos ha)
    (integrable_exp_sq_of_quadratic_lower hV.1.1.continuous ha hb)
  exact ⟨a / 2, C, half_pos ha, hC, ht⟩

end Submission.Obl.Root
