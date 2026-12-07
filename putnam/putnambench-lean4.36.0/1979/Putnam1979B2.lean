import Mathlib

open Set Topology Filter
open scoped Real Interval

private lemma putnam_1979_b2_integral_formula (a b t : ℝ) (hb : a < b) (ht : -1 < t) :
    (∫ x in Icc (0 : ℝ) 1, (b * x + a * (1 - x)) ^ t) =
      (b ^ (t + 1) - a ^ (t + 1)) / ((b - a) * (t + 1)) := by
  have hba : 0 < b - a := sub_pos.mpr hb
  have hne : b - a ≠ 0 := hba.ne'
  have ht1 : t + 1 ≠ 0 := ne_of_gt (by linarith : 0 < t + 1)
  have hset_to_interval :
      (∫ x in Icc (0 : ℝ) 1, (b * x + a * (1 - x)) ^ t) =
        ∫ x in (0 : ℝ)..1, ((b - a) * x + a) ^ t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr ?_
    intro x hx
    ring_nf
  calc
    (∫ x in Icc (0 : ℝ) 1, (b * x + a * (1 - x)) ^ t)
        = ∫ x in (0 : ℝ)..1, ((b - a) * x + a) ^ t := hset_to_interval
    _ = (b - a)⁻¹ * ∫ y in a..b, y ^ t := by
      have h := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := (1 : ℝ))
        (f := fun y : ℝ => y ^ t) (c := b - a) hne (d := a)
      simpa [sub_eq_add_neg, mul_add, add_comm, add_left_comm, add_assoc] using h
    _ = (b - a)⁻¹ * ((b ^ (t + 1) - a ^ (t + 1)) / (t + 1)) := by
      rw [integral_rpow (a := a) (b := b) (r := t) (Or.inl ht)]
    _ = (b ^ (t + 1) - a ^ (t + 1)) / ((b - a) * (t + 1)) := by
      field_simp [hne, ht1]

private lemma putnam_1979_b2_hasDerivAt_closed (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    HasDerivAt
      (fun t : ℝ => ((b ^ (t + 1) - a ^ (t + 1)) / (t + 1)) / (b - a))
      ((b * Real.log b - a * Real.log a) / (b - a) - 1) 0 := by
  have hbpos : 0 < b := lt_trans ha hb
  have hba : b - a ≠ 0 := (sub_pos.mpr hb).ne'
  have hlin : HasDerivAt (fun t : ℝ => t + 1) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const 1
  have hbpow : HasDerivAt (fun t : ℝ => b ^ (t + 1)) (b * Real.log b) 0 := by
    have h := hlin.const_rpow hbpos
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hapow : HasDerivAt (fun t : ℝ => a ^ (t + 1)) (a * Real.log a) 0 := by
    have h := hlin.const_rpow ha
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  have hnum : HasDerivAt (fun t : ℝ => b ^ (t + 1) - a ^ (t + 1))
      (b * Real.log b - a * Real.log a) 0 := hbpow.sub hapow
  have hquot := hnum.div hlin (by norm_num : ((0 : ℝ) + 1) ≠ 0)
  have hF : HasDerivAt
      (fun t : ℝ => ((b ^ (t + 1) - a ^ (t + 1)) / (t + 1)) / (b - a))
      (((b * Real.log b - a * Real.log a) - (b - a)) / (b - a)) 0 := by
    convert hquot.div_const (b - a) using 1
    simp [Real.rpow_one]
  convert hF using 1
  field_simp [hba]

private lemma putnam_1979_b2_target_eq (a b : ℝ) (ha : 0 < a) (hb : a < b) :
    Real.exp ((b * Real.log b - a * Real.log a) / (b - a) - 1) =
      Real.exp (-1) * (b ^ b / a ^ a) ^ (1 / (b - a)) := by
  have hbpos : 0 < b := lt_trans ha hb
  have hpow_pos : 0 < b ^ b / a ^ a :=
    div_pos (Real.rpow_pos_of_pos hbpos b) (Real.rpow_pos_of_pos ha a)
  rw [Real.rpow_def_of_pos hpow_pos]
  rw [Real.log_div (Real.rpow_pos_of_pos hbpos b).ne' (Real.rpow_pos_of_pos ha a).ne']
  rw [Real.log_rpow hbpos, Real.log_rpow ha]
  rw [← Real.exp_add]
  congr 1
  field_simp [(sub_pos.mpr hb).ne']
  ring

-- fun (a, b) => (Real.exp (-1))*(b^b/a^a)^(1/(b-a))
/--
If $0 < a < b$, find $$\lim_{t \to 0} \left( \int_{0}^{1}(bx + a(1-x))^t dx \right)^{\frac{1}{t}}$$ in terms of $a$ and $b$.
-/
theorem putnam_1979_b2
: ∀ a b : ℝ, 0 < a ∧ a < b → Tendsto (fun t : ℝ => (∫ x in Icc 0 1, (b*x + a*(1 - x))^t)^(1/t)) (𝓝[≠] 0) (𝓝 (((fun (a, b) => (Real.exp (-1))*(b^b/a^a)^(1/(b-a))) : ℝ × ℝ → ℝ ) (a, b))) := by
  intro a b hab
  rcases hab with ⟨ha, hb⟩
  let F : ℝ → ℝ := fun t => ((b ^ (t + 1) - a ^ (t + 1)) / (t + 1)) / (b - a)
  let D : ℝ := (b * Real.log b - a * Real.log a) / (b - a) - 1
  have hFderiv : HasDerivAt F D 0 := by
    simpa [F, D] using putnam_1979_b2_hasDerivAt_closed a b ha hb
  have hF0 : F 0 = 1 := by
    have hba : b - a ≠ 0 := (sub_pos.mpr hb).ne'
    dsimp [F]
    field_simp [hba]
    simp [Real.rpow_one]
  have hlogderiv : HasDerivAt (fun t : ℝ => Real.log (F t)) D 0 := by
    simpa [hF0] using hFderiv.log (by rw [hF0]; norm_num : F 0 ≠ 0)
  have hSlope : Tendsto (fun t : ℝ => t⁻¹ * Real.log (F t)) (𝓝[≠] 0) (𝓝 D) := by
    simpa [hF0, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      hlogderiv.tendsto_slope_zero
  have hExp : Tendsto (fun t : ℝ => Real.exp (t⁻¹ * Real.log (F t))) (𝓝[≠] 0)
      (𝓝 (Real.exp D)) := hSlope.rexp
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), -1 < t :=
    Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (by norm_num : (-1 : ℝ) < 0))
  have hformula : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      (∫ x in Icc (0 : ℝ) 1, (b * x + a * (1 - x)) ^ t) = F t := by
    filter_upwards [hnear] with t ht
    dsimp [F]
    rw [putnam_1979_b2_integral_formula a b t hb ht]
    field_simp
  have hFpos : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), 0 < F t :=
    Eventually.filter_mono nhdsWithin_le_nhds
      (hFderiv.continuousAt.eventually (lt_mem_nhds (by rw [hF0]; norm_num : 0 < F 0)))
  have heq : (fun t : ℝ => (∫ x in Icc (0 : ℝ) 1, (b * x + a * (1 - x)) ^ t) ^ (1 / t))
      =ᶠ[𝓝[≠] (0 : ℝ)] (fun t : ℝ => Real.exp (t⁻¹ * Real.log (F t))) := by
    filter_upwards [hformula, hFpos] with t ht hpos
    rw [ht]
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    rw [one_div]
    ring
  have hmain : Tendsto
      (fun t : ℝ => (∫ x in Icc (0 : ℝ) 1, (b * x + a * (1 - x)) ^ t) ^ (1 / t))
      (𝓝[≠] 0) (𝓝 (Real.exp D)) := hExp.congr' heq.symm
  simpa [D, putnam_1979_b2_target_eq a b ha hb] using hmain
