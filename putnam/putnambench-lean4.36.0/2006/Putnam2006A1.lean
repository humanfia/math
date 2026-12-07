import Mathlib

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped Real ENNReal

private lemma putnam_2006_a1_annulus_area (a : ℝ) (ha0 : 0 ≤ a) (ha3 : a ≤ 3) :
    (MeasureTheory.volume : Measure ℂ).real ({w : ℂ | 3 - a ≤ ‖w‖ ∧ ‖w‖ ≤ 3 + a}) =
      12 * Real.pi * a := by
  have hset : ({w : ℂ | 3 - a ≤ ‖w‖ ∧ ‖w‖ ≤ 3 + a}) =
      Metric.closedBall (0 : ℂ) (3 + a) \ Metric.ball (0 : ℂ) (3 - a) := by
    ext w
    simp [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, and_comm]
  have hsub : Metric.ball (0 : ℂ) (3 - a) ⊆ Metric.closedBall (0 : ℂ) (3 + a) := by
    intro w hw
    simp only [Metric.mem_ball, Metric.mem_closedBall] at hw ⊢
    linarith
  rw [hset]
  rw [MeasureTheory.measureReal_diff (μ := (volume : Measure ℂ)) hsub measurableSet_ball
    measure_closedBall_lt_top.ne]
  have h_outer_nonneg : 0 ≤ 3 + a := by linarith
  have h_inner_nonneg : 0 ≤ 3 - a := by linarith
  simp [Measure.real, Complex.volume_closedBall, Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h_outer_nonneg, ENNReal.toReal_ofReal h_inner_nonneg, mul_comm,
    pow_two]
  ring

private lemma putnam_2006_a1_torus_slice_area (z : ℝ) :
    ∫ w : ℂ, ({w : ℂ | (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1}.indicator (fun _ => (1 : ℝ)) w) =
      12 * Real.pi * √(1 - z ^ 2) := by
  by_cases hz : |z| ≤ 1
  · set a : ℝ := √(1 - z ^ 2)
    have ha_def : a = √(1 - z ^ 2) := rfl
    have hz_nonneg : 0 ≤ 1 - z ^ 2 := by
      have hzsq : z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one z).2 hz
      linarith
    have ha0 : 0 ≤ a := by simp [ha_def]
    have ha3 : a ≤ 3 := by
      have harg : 1 - z ^ 2 ≤ (3 : ℝ) ^ 2 := by nlinarith [sq_nonneg z]
      simpa [ha_def] using (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3)).2 harg
    have hset : {w : ℂ | (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1} =
        {w : ℂ | 3 - a ≤ ‖w‖ ∧ ‖w‖ ≤ 3 + a} := by
      ext w
      constructor
      · intro hw
        have hwle : (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1 := hw
        have hw' : (‖w‖ - 3) ^ 2 ≤ a ^ 2 := by
          rw [ha_def, Real.sq_sqrt hz_nonneg]
          exact show (‖w‖ - 3) ^ 2 ≤ 1 - z ^ 2 by linarith
        have habs : |‖w‖ - 3| ≤ a := abs_le_of_sq_le_sq hw' ha0
        rw [abs_le] at habs
        constructor <;> linarith
      · rintro ⟨hw1, hw2⟩
        have habs : |‖w‖ - 3| ≤ a := by
          rw [abs_le]
          constructor <;> linarith
        have hw' : (‖w‖ - 3) ^ 2 ≤ a ^ 2 := by
          rw [sq_le_sq]
          simpa [abs_of_nonneg ha0] using habs
        rw [ha_def, Real.sq_sqrt hz_nonneg] at hw'
        exact show (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1 by linarith
    have hmeas : MeasurableSet {w : ℂ | (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1} := by
      exact (isClosed_le (by fun_prop) continuous_const).measurableSet
    calc
      ∫ w : ℂ, ({w : ℂ | (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1}.indicator (fun _ => (1 : ℝ)) w)
          = (volume : Measure ℂ).real {w : ℂ | (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1} := by
            exact
              (MeasureTheory.integral_indicator_one (μ := (volume : Measure ℂ)) hmeas)
      _ = 12 * Real.pi * √(1 - z ^ 2) := by
            rw [hset, putnam_2006_a1_annulus_area a ha0 ha3, ha_def]
  · have hzgt : 1 < |z| := lt_of_not_ge hz
    have hzsqgt : 1 < z ^ 2 := (one_lt_sq_iff_one_lt_abs z).2 hzgt
    have hset : {w : ℂ | (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1} = ∅ := by
      ext w
      constructor
      · intro hw
        have hwle : (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1 := hw
        exfalso
        nlinarith [sq_nonneg (‖w‖ - 3)]
      · intro hw
        exact False.elim hw
    have hsqrt : √(1 - z ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    rw [hset]
    simp [hsqrt]

private lemma putnam_2006_a1_sqrt_one_sub_sq_integral_all :
    (∫ z : ℝ, (12 * Real.pi) * √(1 - z ^ 2)) = 6 * Real.pi ^ 2 := by
  rw [integral_const_mul]
  have hsupport : Function.support (fun z : ℝ => √(1 - z ^ 2)) ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro z hz
    have hsqrt_ne : √(1 - z ^ 2) ≠ 0 := by
      intro hzero
      exact hz hzero
    have hpos : 0 < 1 - z ^ 2 := by
      by_contra hnot
      exact hsqrt_ne (Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hnot))
    have hzabs : |z| < 1 := (sq_lt_one_iff_abs_lt_one z).1 (by linarith)
    constructor <;> linarith [abs_lt.mp hzabs]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (μ := volume) hsupport]
  rw [integral_sqrt_one_sub_sq]
  ring

private lemma putnam_2006_a1_torus_volume_complex :
    (volume {(p : ℂ × ℝ) | (‖p.1‖ - 3) ^ 2 + p.2 ^ 2 ≤ 1}).toReal =
      6 * Real.pi ^ 2 := by
  let T : Set (ℂ × ℝ) := {p | (‖p.1‖ - 3) ^ 2 + p.2 ^ 2 ≤ 1}
  have hTmeas : MeasurableSet T := by
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hTfinite : volume T ≠ ∞ := by
    let K : Set (ℂ × ℝ) := Metric.closedBall (0 : ℂ) 4 ×ˢ Set.Icc (-1 : ℝ) 1
    have hsub : T ⊆ K := by
      intro p hp
      have hp_le : (‖p.1‖ - 3) ^ 2 + p.2 ^ 2 ≤ 1 := hp
      have hzsq : p.2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (‖p.1‖ - 3)]
      have hwsq : (‖p.1‖ - 3) ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.2]
      have hzabs : |p.2| ≤ 1 := (sq_le_one_iff_abs_le_one p.2).1 hzsq
      have hwabs : |‖p.1‖ - 3| ≤ 1 := by
        have : (‖p.1‖ - 3) ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa using hwsq
        exact abs_le_of_sq_le_sq this zero_le_one
      rw [abs_le] at hwabs
      constructor
      · simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero]
        linarith
      · rw [Set.mem_Icc]
        constructor <;> linarith [abs_le.mp hzabs]
    refine MeasureTheory.measure_ne_top_of_subset hsub ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (by simp)
  have hInt : Integrable (T.indicator (fun _ : ℂ × ℝ => (1 : ℝ))) (volume : Measure (ℂ × ℝ)) := by
    rw [MeasureTheory.integrable_indicator_iff hTmeas]
    exact MeasureTheory.integrableOn_const hTfinite
  calc
    (volume {(p : ℂ × ℝ) | (‖p.1‖ - 3) ^ 2 + p.2 ^ 2 ≤ 1}).toReal
        = ∫ p : ℂ × ℝ, T.indicator (fun _ => (1 : ℝ)) p := by
          exact
            (MeasureTheory.integral_indicator_one (μ := (volume : Measure (ℂ × ℝ))) hTmeas).symm
    _ = ∫ z : ℝ, ∫ w : ℂ, T.indicator (fun _ => (1 : ℝ)) (w, z) := by
      rw [Measure.volume_eq_prod] at hInt ⊢
      exact MeasureTheory.integral_prod_symm _ hInt
    _ = ∫ z : ℝ,
        ∫ w : ℂ, ({w : ℂ | (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1}.indicator (fun _ => (1 : ℝ)) w) := by
      apply integral_congr_ae
      filter_upwards with z
      apply integral_congr_ae
      filter_upwards with w
      by_cases h : (‖w‖ - 3) ^ 2 + z ^ 2 ≤ 1 <;> simp [T, h]
    _ = ∫ z : ℝ, (12 * Real.pi) * √(1 - z ^ 2) := by
      apply integral_congr_ae
      filter_upwards with z
      simpa [mul_assoc] using putnam_2006_a1_torus_slice_area z
    _ = 6 * Real.pi ^ 2 := putnam_2006_a1_sqrt_one_sub_sq_integral_all

private lemma putnam_2006_a1_ineq_iff (r z : ℝ) (hr : 0 ≤ r) :
    ((r ^ 2 + z ^ 2 + 8) ^ 2 ≤ 36 * r ^ 2) ↔ ((r - 3) ^ 2 + z ^ 2 ≤ 1) := by
  constructor
  · intro h
    have hA_nonneg : 0 ≤ r ^ 2 + z ^ 2 + 8 := by nlinarith [sq_nonneg r, sq_nonneg z]
    have h6_nonneg : 0 ≤ 6 * r := by nlinarith
    have hsq : (r ^ 2 + z ^ 2 + 8) ^ 2 ≤ (6 * r) ^ 2 := by nlinarith
    have habs : |r ^ 2 + z ^ 2 + 8| ≤ |6 * r| := (sq_le_sq).1 hsq
    rw [abs_of_nonneg hA_nonneg, abs_of_nonneg h6_nonneg] at habs
    nlinarith
  · intro h
    have hlin : r ^ 2 + z ^ 2 + 8 ≤ 6 * r := by nlinarith
    have hA_nonneg : 0 ≤ r ^ 2 + z ^ 2 + 8 := by nlinarith [sq_nonneg r, sq_nonneg z]
    have h6_nonneg : 0 ≤ 6 * r := by nlinarith [hlin, hA_nonneg]
    have habs : |r ^ 2 + z ^ 2 + 8| ≤ |6 * r| := by
      rw [abs_of_nonneg hA_nonneg, abs_of_nonneg h6_nonneg]
      exact hlin
    have hsq : (r ^ 2 + z ^ 2 + 8) ^ 2 ≤ (6 * r) ^ 2 := (sq_le_sq).2 habs
    nlinarith

-- 6 * Real.pi ^ 2
/--
Find the volume of the region of points $(x,y,z)$ such that
\[
(x^2 + y^2 + z^2 + 8)^2 \leq 36(x^2 + y^2).
\]
-/
theorem putnam_2006_a1
: ((MeasureTheory.volume {(x, y, z) : ℝ × ℝ × ℝ | (x ^ 2 + y ^ 2 + z ^ 2 + 8) ^ 2 ≤ 36 * (x ^ 2 + y ^ 2)}).toReal = ((6 * Real.pi ^ 2) : ℝ )) := by
  let S : Set (ℝ × ℝ × ℝ) :=
    {(x, y, z) : ℝ × ℝ × ℝ |
      (x ^ 2 + y ^ 2 + z ^ 2 + 8) ^ 2 ≤ 36 * (x ^ 2 + y ^ 2)}
  let V : Set (ℂ × ℝ) :=
    {p | (Complex.normSq p.1 + p.2 ^ 2 + 8) ^ 2 ≤ 36 * Complex.normSq p.1}
  let U : Set (ℂ × ℝ) := {p | (‖p.1‖ - 3) ^ 2 + p.2 ^ 2 ≤ 1}
  let ea : (ℝ × ℝ × ℝ) ≃ᵐ ((ℝ × ℝ) × ℝ) :=
    (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm
  let ec : ((ℝ × ℝ) × ℝ) ≃ᵐ (ℂ × ℝ) :=
    MeasurableEquiv.prodCongr Complex.measurableEquivRealProd.symm (MeasurableEquiv.refl ℝ)
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℂ × ℝ) := ea.trans ec
  have hea : MeasurePreserving (ea : (ℝ × ℝ × ℝ) → ((ℝ × ℝ) × ℝ)) := by
    simpa [ea] using
      (MeasurePreserving.symm
        (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
        (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)))
  have hec : MeasurePreserving (ec : ((ℝ × ℝ) × ℝ) → (ℂ × ℝ)) := by
    have h1 : MeasurePreserving (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) :=
      MeasurePreserving.symm Complex.measurableEquivRealProd
        Complex.volume_preserving_equiv_real_prod
    have h2 : MeasurePreserving (MeasurableEquiv.refl ℝ : ℝ → ℝ) := by
      exact MeasurePreserving.id (volume : Measure ℝ)
    exact h1.prod h2
  have he : MeasurePreserving (e : (ℝ × ℝ × ℝ) → (ℂ × ℝ)) := by
    exact hec.comp hea
  have hpre : S = e ⁻¹' V := by
    ext p
    rcases p with ⟨x, yz⟩
    rcases yz with ⟨y, z⟩
    simp [S, V, e, ea, ec, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodCongr,
      Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
      Complex.measurableEquivRealProd_symm_apply, Complex.normSq_apply, pow_two]
  have hVU : V = U := by
    ext p
    have hnorm : 0 ≤ ‖p.1‖ := norm_nonneg p.1
    simpa [V, U, Complex.normSq_eq_norm_sq, pow_two] using
      putnam_2006_a1_ineq_iff ‖p.1‖ p.2 hnorm
  change (MeasureTheory.volume S).toReal = 6 * Real.pi ^ 2
  calc
    (MeasureTheory.volume S).toReal = (MeasureTheory.volume (e ⁻¹' V)).toReal := by rw [hpre]
    _ = (MeasureTheory.volume V).toReal := by rw [he.measure_preimage_equiv V]
    _ = (MeasureTheory.volume U).toReal := by rw [hVU]
    _ = 6 * Real.pi ^ 2 := by
      simpa [U] using putnam_2006_a1_torus_volume_complex
