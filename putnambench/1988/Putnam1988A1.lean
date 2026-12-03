import Mathlib

open MeasureTheory Set

abbrev putnam_1988_a1_solution : ℝ := 6
-- 6

private def putnam_1988_a1_prodRegion : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-(1 + |p.1|)) (1 + |p.1|)}

private lemma putnam_1988_a1_measurable_prodRegion :
    MeasurableSet putnam_1988_a1_prodRegion := by
  dsimp [putnam_1988_a1_prodRegion]
  exact measurableSet_region_between_cc
    ((continuous_const.add continuous_abs).neg.measurable)
    ((continuous_const.add continuous_abs).measurable)
    measurableSet_Icc

private lemma putnam_1988_a1_height_integral :
    (∫ y in Set.Icc (-1 : ℝ) 1, 2 * (1 + |y|)) = 6 := by
  have h_interval : (∫ y in (-1 : ℝ)..1, 2 * (1 + |y|)) = 6 := by
    have hf_left : IntervalIntegrable (fun y : ℝ => 2 * (1 + |y|)) volume (-1) 0 :=
      (continuous_const.mul (continuous_const.add continuous_abs)).intervalIntegrable _ _
    have hf_right : IntervalIntegrable (fun y : ℝ => 2 * (1 + |y|)) volume 0 1 :=
      (continuous_const.mul (continuous_const.add continuous_abs)).intervalIntegrable _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hf_left hf_right
    rw [← hsplit]
    have hleft : (∫ y in (-1 : ℝ)..0, 2 * (1 + |y|)) = 3 := by
      rw [intervalIntegral.integral_congr]
      · rw [show (fun y : ℝ => 2 * (1 + -y)) = fun y : ℝ => (2 : ℝ) - 2 * y by
          funext y
          ring]
        rw [intervalIntegral.integral_sub]
        · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
          norm_num
        · exact intervalIntegral.intervalIntegrable_const
        · exact intervalIntegral.intervalIntegrable_id.const_mul 2
      · intro y hy
        have hy0 : y ≤ 0 := by
          have : y ∈ Set.Icc (-1 : ℝ) 0 := by
            simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using hy
          exact this.2
        simp [abs_of_nonpos hy0]
    have hright : (∫ y in (0 : ℝ)..1, 2 * (1 + |y|)) = 3 := by
      rw [intervalIntegral.integral_congr]
      · rw [show (fun y : ℝ => 2 * (1 + y)) = fun y : ℝ => (2 : ℝ) + 2 * y by
          funext y
          ring]
        rw [intervalIntegral.integral_add]
        · rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
          norm_num
        · exact intervalIntegral.intervalIntegrable_const
        · exact intervalIntegral.intervalIntegrable_id.const_mul 2
      · intro y hy
        have hy0 : 0 ≤ y := by
          have : y ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hy
          exact this.1
        simp [abs_of_nonneg hy0]
    rw [hleft, hright]
    norm_num
  rw [← h_interval]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact integral_Icc_eq_integral_Ioc

private lemma putnam_1988_a1_volume_prodRegion :
    volume putnam_1988_a1_prodRegion = ENNReal.ofReal 6 := by
  rw [Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply putnam_1988_a1_measurable_prodRegion]
  have hsection : ∀ y : ℝ,
      volume (Prod.mk y ⁻¹' putnam_1988_a1_prodRegion) =
        (Set.Icc (-1 : ℝ) 1).indicator
          (fun y : ℝ => ENNReal.ofReal (2 * (1 + |y|))) y := by
    intro y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · have hy' : (-1 : ℝ) ≤ y ∧ y ≤ 1 := by simpa using hy
      have hpre :
          Prod.mk y ⁻¹' putnam_1988_a1_prodRegion =
            Set.Icc (-(1 + |y|)) (1 + |y|) := by
        ext x
        simp [putnam_1988_a1_prodRegion, hy']
      rw [hpre, Real.volume_Icc, Set.indicator_of_mem hy]
      congr 1
      ring
    · have hy' : ¬ ((-1 : ℝ) ≤ y ∧ y ≤ 1) := by simpa using hy
      have hpre : Prod.mk y ⁻¹' putnam_1988_a1_prodRegion = (∅ : Set ℝ) := by
        ext x
        simp [putnam_1988_a1_prodRegion, hy']
      rw [hpre, Set.indicator_of_notMem hy]
      simp
  rw [lintegral_congr hsection]
  rw [lintegral_indicator measurableSet_Icc]
  have hcont : Continuous fun y : ℝ => 2 * (1 + |y|) :=
    continuous_const.mul (continuous_const.add continuous_abs)
  have hint :
      Integrable (fun y : ℝ => 2 * (1 + |y|))
        (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    (hcont.integrableOn_Icc (μ := volume) (a := (-1 : ℝ)) (b := 1)).integrable
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun y : ℝ => 2 * (1 + |y|) :=
    ae_of_all _ (fun y => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [putnam_1988_a1_height_integral]

private lemma putnam_1988_a1_measurePreserving_coords :
    MeasurePreserving (fun p : Fin 2 → ℝ => (p 1, p 0)) volume volume := by
  have hpi :
      MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) volume volume :=
    volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
  have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact Measure.measurePreserving_swap
  simpa [Function.comp_def, MeasurableEquiv.piFinTwo_apply] using hswap.comp hpi

/--
Let $R$ be the region consisting of the points $(x,y)$ of the cartesian plane satisfying both $|x|-|y| \leq 1$ and $|y| \leq 1$. Find the area of $R$.
-/
theorem putnam_1988_a1
    (R : Set (Fin 2 → ℝ))
    (hR : R = {p | |p 0| - |p 1| ≤ 1 ∧ |p 1| ≤ 1}) :
    (volume R).toReal = putnam_1988_a1_solution :=
by
  rw [putnam_1988_a1_solution]
  have hpre : R = (fun p : Fin 2 → ℝ => (p 1, p 0)) ⁻¹' putnam_1988_a1_prodRegion := by
    ext p
    rw [hR]
    dsimp [putnam_1988_a1_prodRegion]
    constructor
    · rintro ⟨hx, hy⟩
      constructor
      · rw [mem_Icc, ← abs_le]
        exact hy
      · rw [mem_Icc, ← abs_le]
        linarith [abs_nonneg (p 1)]
    · rintro ⟨hy, hx⟩
      constructor
      · rw [mem_Icc, ← abs_le] at hx
        linarith
      · rw [mem_Icc, ← abs_le] at hy
        exact hy
  have hmeasure : volume R = volume putnam_1988_a1_prodRegion := by
    rw [hpre]
    exact putnam_1988_a1_measurePreserving_coords.measure_preimage
      putnam_1988_a1_measurable_prodRegion.nullMeasurableSet
  calc
    (volume R).toReal = (volume putnam_1988_a1_prodRegion).toReal := by rw [hmeasure]
    _ = 6 := by
      rw [putnam_1988_a1_volume_prodRegion, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (6 : ℝ))]
