import Submission.Obl.iharm_step_fitted_velocity_bound.Spatial

namespace Submission.Obl.iharm_step_fitted_velocity_bound

open Submission.Obl.iharm_final_fitted_limit (fittedFrame fittedFrame_increment)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma future_log_profile {K r t ε : ℝ} (hK : 2 ≤ K) (hr : 0 < r)
    (hε : 0 < ε) (hεt : ε < t) :
    (1 + Real.log K) ^ 2 + |Real.log ((t + ε) / r)| ≤
      (1 + Real.log 2) * ((1 + Real.log K) ^ 2 + |Real.log (t / r)|) := by
  have ht : 0 < t := hε.trans hεt
  have hT : 0 < t + ε := by positivity
  have hratio : 1 ≤ (t + ε) / t := (le_div_iff₀ ht).2 (by linarith)
  have hratio2 : (t + ε) / t ≤ 2 := (div_le_iff₀ ht).2 (by linarith)
  have hlogpos : 0 ≤ Real.log ((t + ε) / t) := Real.log_nonneg hratio
  have hlog2 := Real.log_le_log (by positivity : 0 < (t + ε) / t) hratio2
  have hid : Real.log ((t + ε) / r) = Real.log (t / r) + Real.log ((t + ε) / t) := by
    rw [Real.log_div hT.ne' hr.ne', Real.log_div ht.ne' hr.ne',
      Real.log_div hT.ne' ht.ne']
    ring
  have hab : |Real.log ((t + ε) / r)| ≤ |Real.log (t / r)| + Real.log 2 := by
    rw [hid]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hlogpos]; linarith)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hL : 1 ≤ (1 + Real.log K) ^ 2 := by nlinarith only [hlogK, sq_nonneg (Real.log K)]
  have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hF : 1 ≤ (1 + Real.log K) ^ 2 + |Real.log (t / r)| := by
    linarith only [hL, abs_nonneg (Real.log (t / r))]
  nlinarith only [hab, mul_le_mul_of_nonneg_left hF hlog2pos]

/-- Transfer the centered spatial estimate to the future slice of a fitted frame. -/
lemma fitted_spatial_increment {v : E × ℝ → ℝ} {r D : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (x₀ p : E) (a : ℝ)
    (hb : ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K →
      0 < t → t ≤ 2 * K → ∀ h : E, ‖h‖ ≤ t →
      |fittedFrame v r x₀ p a (x + h, t) - fittedFrame v r x₀ p a (x, t)| ≤
        D * t * ((1 + Real.log K) ^ 2 + |Real.log t|))
    {K ε t : ℝ} {x : E} (hK : 2 ≤ K) (hε : 0 < ε) (hεr : ε ≤ r)
    (hεt : ε < t) (htK : t ≤ K * r)
    (hx : ‖x - x₀ - (t - r) • p‖ ≤ K * r) (h : E) (hh : ‖h‖ ≤ t + ε) :
    |v (x + ε • p + h, t + ε) - v (x + ε • p, t + ε) - inner ℝ p h| ≤
      (D * (1 + Real.log 2)) * (t + ε) *
        ((1 + Real.log K) ^ 2 + |Real.log (t / r)|) := by
  let y : E := r⁻¹ • (x - x₀ - (t - r) • p)
  let s : ℝ := (t + ε) / r
  have ht : 0 < t := hε.trans hεt
  have hs : 0 < s := by dsimp [s]; positivity
  have hy : ‖y‖ ≤ K := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
    exact (inv_mul_le_iff₀ hr).2 (by nlinarith only [hx])
  have hsK : s ≤ 2 * K := by
    dsimp [s]
    apply (div_le_iff₀ hr).2
    nlinarith only [htK, hεr, hK, hr]
  have hsmall : ‖r⁻¹ • h‖ ≤ s := by
    dsimp [s]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div]
    exact (div_le_div_iff_of_pos_right hr).2 hh
  have hxy : x₀ + r • y + (r * (s - 1)) • p = x + ε • p := by
    have hs' : r * (s - 1) = t + ε - r := by dsimp [s]; field_simp
    dsimp [y]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, hs']
    module
  have hrs : r * s = t + ε := by dsimp [s]; field_simp
  have he := fittedFrame_increment v hr.ne' x₀ p a y s p a (r⁻¹ • h) 0
  simp only [add_zero, sub_self, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero, sub_zero, zero_smul,
    hxy, hrs] at he
  simp only [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at he
  have hbound := hb K hK y s hy hs hsK (r⁻¹ • h) hsmall
  rw [he, abs_div, abs_of_pos hr] at hbound
  have hbound' := (div_le_iff₀ hr).1 hbound
  have hprof := future_log_profile hK hr hε hεt
  have hmul := mul_le_mul_of_nonneg_left hprof (mul_nonneg hD (show 0 ≤ t + ε by positivity))
  dsimp [s] at hbound'
  calc
    |v (x + ε • p + h, t + ε) - v (x + ε • p, t + ε) - inner ℝ p h| ≤
        D * (t + ε) * ((1 + Real.log K) ^ 2 + |Real.log ((t + ε) / r)|) := by
      convert hbound' using 1
      field_simp
    _ ≤ (D * (1 + Real.log 2)) * (t + ε) *
        ((1 + Real.log K) ^ 2 + |Real.log (t / r)|) := by
      nlinarith only [hmul]

end Submission.Obl.iharm_step_fitted_velocity_bound
