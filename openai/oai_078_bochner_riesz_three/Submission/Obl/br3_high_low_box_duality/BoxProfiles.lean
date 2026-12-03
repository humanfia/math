import Submission.Obl.br3_high_low_box_duality.Data

namespace Submission.Obl.br3_high_low_box_duality

open scoped BigOperators
open MeasureTheory
open Submission.Lib.BR3HighLow (incidenceCount)

theorem box_hp_eq_ite (a R t : ℝ) :
    hp a R t = (if |t| ≤ a then 1 else 0) - a / R * (if |t| ≤ R then 1 else 0) := by
  classical
  simp only [hp, Set.indicator_apply, Set.mem_Icc, ← abs_le]

theorem box_hp_measurable (a R : ℝ) : Measurable (hp a R) := by
  exact (measurable_const.indicator measurableSet_Icc).sub
    ((measurable_const.indicator measurableSet_Icc).const_mul _)

theorem box_tube_measurable (a R : ℝ) (l : Plane) : Measurable (tube a R l) := by
  exact (box_hp_measurable a R).comp (by fun_prop)

theorem box_hp_abs_le (a R t : ℝ) : |hp a R t| ≤ 1 + |a / R| := by
  rw [box_hp_eq_ite]
  have hb := abs_sub (1 : ℝ) (a / R)
  split_ifs <;>
    simp only [mul_one, mul_zero, sub_zero, zero_sub, abs_neg, abs_one, abs_zero] at * <;>
    linarith [abs_nonneg (a / R)]

theorem box_tube_zero {a R : ℝ} (haR : a ≤ R) (l : Plane) (z : ℝ × ℝ)
    (hz : R < |z.2 - l 0 * z.1 - l 1|) : tube a R l z = 0 := by
  rw [tube, box_hp_eq_ite]
  simp [not_le.mpr hz, not_le.mpr (haR.trans_lt hz)]

theorem box_profile_parameters {ρ K : ℝ} (hρ : 0 < ρ) (hK : 4 ≤ K) :
    0 < K * ρ - ρ / 2 ∧ 2 * ρ ≤ K * ρ - ρ / 2 ∧
      0 ≤ 2 * ρ / (K * ρ - ρ / 2) ∧ 2 * ρ / (K * ρ - ρ / 2) ≤ 4 / K := by
  have hKpos : 0 < K := by linarith
  have hprod : 4 * ρ ≤ K * ρ := mul_le_mul_of_nonneg_right hK hρ.le
  have hR : 0 < K * ρ - ρ / 2 := by linarith
  refine ⟨hR, by linarith, by positivity, ?_⟩
  apply (div_le_div_iff₀ hR hKpos).mpr
  nlinarith

theorem box_residual_close {ρ : ℝ} (hρ : 0 ≤ ρ) {p l : Plane}
    (hl : |l 0| ≤ 1) {z : ℝ × ℝ} (hz : z ∈ pointSquare (4 * ρ) p) :
    |(z.2 - l 0 * z.1 - l 1) - (p 1 - l 0 * p 0 - l 1)| ≤ ρ / 2 := by
  have h0 : |z.1 - p 0| ≤ ρ / 4 := by
    apply abs_le.mpr
    constructor <;> linarith [hz.1.1, hz.1.2]
  have h1 : |z.2 - p 1| ≤ ρ / 4 := by
    apply abs_le.mpr
    constructor <;> linarith [hz.2.1, hz.2.2]
  calc
    _ = |(z.2 - p 1) - l 0 * (z.1 - p 0)| := by congr 1; ring
    _ ≤ |z.2 - p 1| + |l 0 * (z.1 - p 0)| := abs_sub _ _
    _ = |z.2 - p 1| + |l 0| * |z.1 - p 0| := by rw [abs_mul]
    _ ≤ ρ / 4 + 1 * (ρ / 4) := add_le_add h1 (mul_le_mul hl h0 (abs_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The fine strip dominates the original incidence on every small point square;
the coarse strip stays inside exactly the width `K*ρ` at its centre. -/
theorem box_profile_local {ρ K : ℝ} (hρ : 0 < ρ) (hK : 4 ≤ K)
    {p l : Plane} (hl : |l 0| ≤ 1) {z : ℝ × ℝ}
    (hz : z ∈ pointSquare (4 * ρ) p) :
    incidenceIndicator ρ p l - (4 / K) * incidenceIndicator (K * ρ) p l ≤
      tube (2 * ρ) (K * ρ - ρ / 2) l z := by
  classical
  have hdiff := box_residual_close hρ.le hl hz
  obtain ⟨hR, haR, hc0, hc⟩ := box_profile_parameters hρ hK
  let v := z.2 - l 0 * z.1 - l 1
  let u := p 1 - l 0 * p 0 - l 1
  have hf : incidenceIndicator ρ p l ≤ if |v| ≤ 2 * ρ then 1 else 0 := by
    by_cases hu : |u| ≤ ρ
    · have hv : |v| ≤ 2 * ρ := by
        have hh := abs_add_le (v - u) u
        rw [sub_add_cancel] at hh
        dsimp [v, u] at *
        linarith
      simp [incidenceIndicator, u, hu, hv]
    · change (if |u| ≤ ρ then (1 : ℝ) else 0) ≤ _
      rw [if_neg hu]
      split_ifs <;> norm_num
  have hcoarse : (if |v| ≤ K * ρ - ρ / 2 then (1 : ℝ) else 0) ≤
      incidenceIndicator (K * ρ) p l := by
    by_cases hv : |v| ≤ K * ρ - ρ / 2
    · have hu : |u| ≤ K * ρ := by
        have hh := abs_sub v (v - u)
        rw [sub_sub_cancel] at hh
        dsimp [v, u] at *
        linarith
      simp [incidenceIndicator, u, hu, hv]
    · simp only [if_neg hv, incidenceIndicator]
      split_ifs <;> norm_num
  have hlow : (2 * ρ / (K * ρ - ρ / 2)) * (if |v| ≤ K * ρ - ρ / 2 then (1 : ℝ) else 0) ≤
      (4 / K) * incidenceIndicator (K * ρ) p l := by
    apply mul_le_mul hc hcoarse
    · split_ifs <;> norm_num
    · positivity
  rw [tube, box_hp_eq_ite]
  change _ ≤ (if |v| ≤ 2 * ρ then 1 else 0) - _ * (if |v| ≤ K * ρ - ρ / 2 then 1 else 0)
  linarith

theorem box_square_horizontal {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {p : Plane}
    (hp : |p 0| ≤ 1) {z : ℝ × ℝ} (hz : z ∈ pointSquare (4 * ρ) p) : |z.1| ≤ 2 := by
  have h0 : |z.1 - p 0| ≤ ρ / 4 := by
    apply abs_le.mpr
    constructor <;> linarith [hz.1.1, hz.1.2]
  have hh := abs_add_le (z.1 - p 0) (p 0)
  rw [sub_add_cancel] at hh
  linarith

end Submission.Obl.br3_high_low_box_duality
