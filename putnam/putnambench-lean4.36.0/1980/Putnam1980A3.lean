import Mathlib

open MeasureTheory Set

private noncomputable abbrev putnam_1980_a3_integrand (x : ℝ) : ℝ :=
  1 / (1 + (Real.tan x) ^ (Real.sqrt 2))

private lemma putnam_1980_a3_integrand_continuousOn :
    ContinuousOn putnam_1980_a3_integrand (Set.Ioo 0 (Real.pi / 2)) := by
  have htan : ContinuousOn Real.tan (Set.Ioo 0 (Real.pi / 2)) := by
    exact Real.continuousOn_tan_Ioo.mono (by
      intro x hx
      constructor <;> linarith [hx.1, hx.2, Real.pi_pos])
  have hp : ContinuousOn (fun x : ℝ => (Real.tan x) ^ (Real.sqrt 2))
      (Set.Ioo 0 (Real.pi / 2)) := by
    refine htan.rpow_const ?_
    intro x hx
    left
    exact (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2).ne'
  have hden : ContinuousOn (fun x : ℝ => 1 + (Real.tan x) ^ (Real.sqrt 2))
      (Set.Ioo 0 (Real.pi / 2)) := continuousOn_const.add hp
  exact continuousOn_const.div hden (by
    intro x hx
    have htanpos : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
    have hpow_nonneg : 0 ≤ (Real.tan x) ^ (Real.sqrt 2) := Real.rpow_nonneg htanpos.le _
    have hpos : (0 : ℝ) < 1 + (Real.tan x) ^ (Real.sqrt 2) := by linarith
    exact hpos.ne')

private lemma putnam_1980_a3_integrableOn :
    IntegrableOn putnam_1980_a3_integrand (Set.Ioo 0 (Real.pi / 2)) := by
  have hmeas : AEStronglyMeasurable putnam_1980_a3_integrand
      (volume.restrict (Set.Ioo 0 (Real.pi / 2))) :=
    putnam_1980_a3_integrand_continuousOn.aestronglyMeasurable measurableSet_Ioo
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Set.Ioo 0 (Real.pi / 2))) := by
    exact integrable_const (1 : ℝ)
  exact Integrable.mono' hconst hmeas (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have htanpos : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
    have hpow_nonneg : 0 ≤ (Real.tan x) ^ (Real.sqrt 2) := Real.rpow_nonneg htanpos.le _
    have hdenpos : 0 < 1 + (Real.tan x) ^ (Real.sqrt 2) := by linarith
    have hnonneg : 0 ≤ 1 / (1 + (Real.tan x) ^ (Real.sqrt 2)) := by positivity
    dsimp [putnam_1980_a3_integrand]
    rw [abs_of_nonneg hnonneg]
    exact (div_le_one₀ hdenpos).2 (by linarith))

private lemma putnam_1980_a3_reflect_add (x : ℝ) (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    putnam_1980_a3_integrand x + putnam_1980_a3_integrand (Real.pi / 2 - x) = 1 := by
  have htanpos : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  have hpowpos : 0 < (Real.tan x) ^ (Real.sqrt 2) := Real.rpow_pos_of_pos htanpos _
  have hpow_ne : (Real.tan x) ^ (Real.sqrt 2) ≠ 0 := hpowpos.ne'
  have hreflect : (Real.tan (Real.pi / 2 - x)) ^ (Real.sqrt 2) =
      ((Real.tan x) ^ (Real.sqrt 2))⁻¹ := by
    rw [Real.tan_pi_div_two_sub]
    exact Real.inv_rpow htanpos.le _
  dsimp [putnam_1980_a3_integrand]
  rw [hreflect]
  field_simp [hpow_ne]
  ring

noncomputable abbrev putnam_1980_a3_solution : ℝ := Real.pi / 4
-- Real.pi / 4
/--
Evaluate $\int_0^{\pi/2}\frac{dx}{1+(\tan x)^{\sqrt{2}}}$.
-/
theorem putnam_1980_a3
: ∫ x in Set.Ioo 0 (Real.pi / 2), 1 / (1 + (Real.tan x) ^ (Real.sqrt 2)) = putnam_1980_a3_solution :=
by
  have hle : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hfi : IntervalIntegrable putnam_1980_a3_integrand volume 0 (Real.pi / 2) := by
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).2 putnam_1980_a3_integrableOn
  have hfireflect : IntervalIntegrable
      (fun x : ℝ => putnam_1980_a3_integrand (Real.pi / 2 - x))
      volume 0 (Real.pi / 2) := by
    simpa using (hfi.comp_sub_left (Real.pi / 2)).symm
  have hsum_ae :
      (fun x : ℝ => putnam_1980_a3_integrand x +
        putnam_1980_a3_integrand (Real.pi / 2 - x))
        =ᵐ[volume.restrict (Set.Ioc 0 (Real.pi / 2))] fun _ => (1 : ℝ) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact putnam_1980_a3_reflect_add x hx
  have hsum_interval :
      ∫ x in 0..(Real.pi / 2),
          putnam_1980_a3_integrand x + putnam_1980_a3_integrand (Real.pi / 2 - x) =
        Real.pi / 2 := by
    calc
      ∫ x in 0..(Real.pi / 2),
          putnam_1980_a3_integrand x + putnam_1980_a3_integrand (Real.pi / 2 - x)
          = ∫ _x in 0..(Real.pi / 2), (1 : ℝ) := by
            refine intervalIntegral.integral_congr_ae_restrict ?_
            simpa [Set.uIoc_of_le hle] using hsum_ae
      _ = Real.pi / 2 := by simp
  have hreflect_interval :
      ∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand (Real.pi / 2 - x) =
        ∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x := by
    simpa using (intervalIntegral.integral_comp_sub_left
      (f := putnam_1980_a3_integrand) (a := 0) (b := Real.pi / 2) (Real.pi / 2))
  have htwo : 2 * (∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x) =
      Real.pi / 2 := by
    calc
      2 * (∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x)
          = (∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x) +
            (∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x) := by ring
      _ = (∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x) +
            (∫ x in 0..(Real.pi / 2),
              putnam_1980_a3_integrand (Real.pi / 2 - x)) := by
              rw [hreflect_interval]
      _ = ∫ x in 0..(Real.pi / 2),
            putnam_1980_a3_integrand x + putnam_1980_a3_integrand (Real.pi / 2 - x) := by
              rw [intervalIntegral.integral_add hfi hfireflect]
      _ = Real.pi / 2 := hsum_interval
  have hinterval :
      ∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x = Real.pi / 4 := by
    nlinarith
  have hset : ∫ x in Set.Ioo 0 (Real.pi / 2), putnam_1980_a3_integrand x =
      ∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x := by
    rw [← integral_Ioc_eq_integral_Ioo]
    rw [← intervalIntegral.integral_of_le hle]
  calc
    ∫ x in Set.Ioo 0 (Real.pi / 2), 1 / (1 + (Real.tan x) ^ (Real.sqrt 2))
        = ∫ x in Set.Ioo 0 (Real.pi / 2), putnam_1980_a3_integrand x := by rfl
    _ = ∫ x in 0..(Real.pi / 2), putnam_1980_a3_integrand x := hset
    _ = putnam_1980_a3_solution := by
      simpa [putnam_1980_a3_solution] using hinterval
