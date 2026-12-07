-- Adapted from this LOT tree, o008/x0024 at ccf3df7, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/HeatScale.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.ParametrixTrace

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatScale

open Real Set

noncomputable section

def width (r : ℝ) := r^(3/5:ℝ)
def time (r : ℝ) := (2*(width r)^2)⁻¹
def dimension (t : ℝ) := t⁻¹ * sqrt t⁻¹

theorem width_pos {r : ℝ} (hr : 0 < r) : 0 < width r := rpow_pos_of_pos hr _
theorem time_pos {r : ℝ} (hr : 0 < r) : 0 < time r := by have := width_pos hr; dsimp only [time]; positivity

theorem width_sq {r : ℝ} (hr : 0 ≤ r) : (width r)^2 = r^(6/5:ℝ) := by
  rw [width,← rpow_natCast (r^(_ : ℝ)),← rpow_mul hr]; norm_num

theorem inv_time {r : ℝ} (hr : 0 ≤ r) : (time r)⁻¹ = 2*r^(6/5:ℝ) := by rw [time,inv_inv,width_sq hr]

theorem time_le {r : ℝ} (hr : 0 < r) : time r ≤ r^(-(6/5):ℝ) := by
  rw [time,width_sq hr.le,rpow_neg hr.le]
  exact inv_anti₀ (rpow_pos_of_pos hr _) (by linarith only [rpow_nonneg hr.le (6/5:ℝ)])

theorem normalized {r : ℝ} (hr : 0 < r) : sqrt (2*time r) = (width r)⁻¹ := by
  have hw := width_pos hr
  rw [time,show 2*(2*(width r)^2)⁻¹ = ((width r)^2)⁻¹ by ring,sqrt_inv,sqrt_sq hw.le]

theorem dimension_eq {t : ℝ} (ht : 0 ≤ t) : dimension t = ((sqrt t)^3)⁻¹ := by
  rw [dimension,sqrt_inv,← mul_inv]
  congr 1
  calc
    _ = (sqrt t)^2*sqrt t := by rw [sq_sqrt ht]
    _ = _ := by ring

theorem dimension_at_time {r : ℝ} (hr : 0 < r) :
    dimension (time r) = (2*sqrt 2)*r^(9/5:ℝ) := by
  rw [dimension,inv_time hr.le,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_eq_rpow (r^(_ : ℝ)),
    ← rpow_mul hr.le]
  calc
    _ = (2*sqrt 2)*(r^(6/5:ℝ)*r^((6/5:ℝ)*(1/2))) := by ring
    _ = _ := by rw [← rpow_add hr]; norm_num

/-- On the later half of the Duhamel integral the squared Gaussian row loses
at most a constant times the endpoint's three-dimensional heat scale. -/
theorem late_width {t s L : ℝ} (ht : 0 < t) (hs : t/2 ≤ s) (hL : 0 < L) :
    ((L*sqrt s)^3)⁻¹ ≤ (8/(L^3))*dimension t := by
  have hs₀ : 0 < s := (half_pos ht).trans_le hs
  have hst : sqrt t ≤ 2*sqrt s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt ht.le,mul_pow,sq_sqrt hs₀.le]
    linarith
  have hcube := pow_le_pow_left₀ (sqrt_nonneg t) hst 3
  rw [dimension_eq ht.le]
  have ht₁ := sqrt_pos.mpr ht
  have hs₁ := sqrt_pos.mpr hs₀
  field_simp
  nlinarith only [hcube]

/-- The unsigned count in the frozen o046 normalization bounds every finite
partial sum of the heat operator at the time used for its squared rows. -/
theorem heat_bound {ι : Type*} (e : ι → ℝ) {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hs : Summable (fun i => exp (-((e i/width r)^2)/4)))
    (h : (∑' i, exp (-((e i/width r)^2)/4)) ≤ A*r^(9/5:ℝ)) (S : Finset ι) :
    ∑ i ∈ S, exp (-time r*(e i)^2) ≤ A*dimension (time r) := by
  have hw := width_pos hr
  have he (x : ℝ) : -time r*x^2 ≤ -((x/width r)^2)/4 := by
    rw [time,div_pow]
    field_simp
    nlinarith only [sq_nonneg x]
  have hconst : 1 ≤ 2*sqrt 2 := by nlinarith only [sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2),sqrt_one]
  calc
    _ ≤ ∑ i ∈ S, exp (-((e i/width r)^2)/4) := Finset.sum_le_sum (fun i _ => exp_le_exp.mpr (he _))
    _ ≤ _ := (hs.sum_le_tsum S (fun _ _ => exp_nonneg _)).trans h
    _ ≤ _ := by
      rw [dimension_at_time hr]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (rpow_nonneg hr.le _) hconst) hA

end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.HeatScale
