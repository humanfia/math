import Submission.Obl.k4_critical_derivative_evaluation_lists.CoefficientBounds

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section

/-- A norm bound on the polynomial center, together with a conull bound on
the actual scalar value, suffices for both clustering and subbin caps. -/
theorem grouped_bands_of_norm_local_bands
    {Y Γ : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (time : Y → ℝ) (coef : Y → Coeff) (group : Y → Γ)
    (hcoef : Measurable coef) (htime : Measurable time)
    (W : Γ → ℝ) (a h B C K d : ℝ)
    (ha : 0 < a) (hh : 0 < h) (hh1 : h ≤ 1) (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hW : ∀ g, 0 ≤ W g) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hK : 26 * C ≤ K) (hsmall : 13 * a ≤ 1) (hKh : K * h ≤ a)
    (hunit : ∀ᵐ y ∂μ, time y ∈ Icc (0 : ℝ) 1)
    (hvalue : ∀ᵐ y ∂μ, |quadratic (coef y) (time y)| ≤ B)
    (hnorm : ∀ y, ‖coef y‖ ≤ 3 * B) (haffine : ∀ y, coef y 2 = 0)
    (hmass : ∀ g, (μ.restrict {y | group y = g}).real univ ≤ C * W g)
    (hlocal : ∀ g lo hi (b : Coeff) r,
      0 ≤ lo → lo ≤ hi → hi ≤ 1 → a ≤ r → r ≤ 1 →
      ‖b‖ ≤ 4 * B + 4 + r → |b 2| ≤ r →
      μ.real {y | group y = g ∧ time y ∈ Icc lo hi ∧
        |quadratic (coef y) (time y) - quadratic b (time y)| ≤ r} ≤
        C * (hi - lo + h) * W g * r ^ d) :
    (∀ g (b : Coeff) r, a ≤ r → (∃ y, coef y ∈ Metric.ball b r) →
      (μ.restrict {y | group y = g}).real
        {y | |quadratic (coef y) (time y) - quadratic b (time y)| ≤ 3 * r} ≤
        K * W g * r ^ d) ∧
    (∀ g (u j : ℤ),
      (μ.restrict {y | group y = g ∧ ⌊time y / h⌋ = u}).real
        {y | |quadratic (coef y) (time y) - a * (j : ℝ)| ≤ 10 * a + 3 * K * h} ≤
        K * h * W g * a ^ d) := by
  have hKm : 6 * C ≤ K := by linarith
  have hK3 : 3 * C ≤ K := by linarith
  have hradius : 10 * a + 3 * K * h ≤ 13 * a := by
    calc
      _ = 10 * a + 3 * (K * h) := by ring
      _ ≤ 10 * a + 3 * a := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hKh (by norm_num))
      _ = _ := by ring
  have hm (b : Coeff) (r : ℝ) :
      MeasurableSet {y | |quadratic (coef y) (time y) - quadratic b (time y)| ≤ r} := by
    apply measurableSet_le ?_ measurable_const
    unfold quadratic
    fun_prop
  constructor
  · intro g b r har hex
    have hWg : 0 ≤ W g := hW g
    have hr : 0 < r := ha.trans_le har
    by_cases hsmallr : 3 * r ≤ 1
    · obtain ⟨y, hy⟩ := hex
      have hdist : ‖coef y - b‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
      have hb1 : ‖b‖ ≤ 4 * B + 4 + 3 * r := by
        have htri : ‖b‖ ≤ ‖coef y‖ + ‖coef y - b‖ := by
          have hh' := norm_sub_le (coef y) (coef y - b)
          simpa only [sub_sub_cancel] using hh'
        linarith [hnorm y]
      have hb2 : |b 2| ≤ 3 * r := by
        have hh' : |coef y 2 - b 2| < r := (PiLp.norm_apply_le (coef y - b) 2).trans_lt hdist
        rw [haffine y, zero_sub, abs_neg] at hh'
        linarith
      have hle : (μ.restrict {y | group y = g}).real
          {y | |quadratic (coef y) (time y) - quadratic b (time y)| ≤ 3 * r} ≤
          μ.real {y | group y = g ∧ time y ∈ Icc (0 : ℝ) 1 ∧
            |quadratic (coef y) (time y) - quadratic b (time y)| ≤ 3 * r} := by
        rw [measureReal_restrict_apply (hm b (3 * r))]
        apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hunit] with y hy hmem
        exact ⟨hmem.2, hy, hmem.1⟩
      have hraw := hlocal g 0 1 b (3 * r) (by norm_num) (by norm_num) le_rfl
        (by linarith) hsmallr hb1 hb2
      have hthree : (3 : ℝ) ^ d ≤ 3 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hd1
      have hrd : (3 * r) ^ d ≤ 3 * r ^ d := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le]
        exact mul_le_mul_of_nonneg_right hthree (Real.rpow_nonneg hr.le _)
      have hbound : C * (1 - 0 + h) * W g * (3 * r) ^ d ≤ 6 * C * W g * r ^ d := by
        calc
          _ ≤ C * 2 * W g * (3 * r ^ d) := by gcongr <;> linarith
          _ = _ := by ring
      exact hle.trans (hraw.trans (hbound.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKm (hW g)) (Real.rpow_nonneg hr.le _))))
    · have hrd : 1 ≤ 3 * r ^ d := by
        by_cases hr1 : r ≤ 1
        · have hh' := Real.self_le_rpow_of_le_one hr.le hr1 hd1
          linarith
        · have hh' := Real.one_le_rpow (le_of_not_ge hr1) hd
          linarith
      have hle : (μ.restrict {y | group y = g}).real
          {y | |quadratic (coef y) (time y) - quadratic b (time y)| ≤ 3 * r} ≤ C * W g :=
        (measureReal_mono (Set.subset_univ _)).trans (hmass g)
      calc
        _ ≤ C * W g := hle
        _ ≤ 3 * C * W g * r ^ d := by nlinarith only [mul_le_mul_of_nonneg_left hrd (mul_nonneg hC (hW g))]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK3 (hW g)) (Real.rpow_nonneg hr.le _)
  · intro g u j
    have hWg : 0 ≤ W g := hW g
    let lo := max 0 ((u : ℝ) * h)
    let hi := min 1 ((u : ℝ) * h + h)
    let b : Coeff := WithLp.toLp 2 ![a * (j : ℝ), 0, 0]
    have hbnorm : ‖b‖ ≤ |a * (j : ℝ)| := by
      simpa [b] using coeff_norm_le_abs_add b
    have hquad (t : ℝ) : quadratic b t = a * (j : ℝ) := by simp [b, quadratic]
    have hinterval (y : Y) (hy : time y ∈ Icc (0 : ℝ) 1) (hu : ⌊time y / h⌋ = u) :
        time y ∈ Icc lo hi := by
      have hlo := Int.floor_le (time y / h)
      have hhi := Int.lt_floor_add_one (time y / h)
      rw [hu] at hlo hhi
      have hlo' := (le_div_iff₀ hh).mp hlo
      have hhi' := (div_lt_iff₀ hh).mp hhi
      exact ⟨max_le hy.1 hlo', le_min hy.2 (by linarith)⟩
    have hmeas : MeasurableSet
        {y | |quadratic (coef y) (time y) - a * (j : ℝ)| ≤ 10 * a + 3 * K * h} := by
      simpa only [hquad] using hm b (10 * a + 3 * K * h)
    rw [measureReal_restrict_apply hmeas]
    by_cases horder : lo ≤ hi
    · by_cases hcenter : ‖b‖ ≤ 4 * B + 4 + 13 * a
      · have hle : μ.real ({y | |quadratic (coef y) (time y) - a * (j : ℝ)| ≤
              10 * a + 3 * K * h} ∩ {y | group y = g ∧ ⌊time y / h⌋ = u}) ≤
            μ.real {y | group y = g ∧ time y ∈ Icc lo hi ∧
              |quadratic (coef y) (time y) - quadratic b (time y)| ≤ 13 * a} := by
          apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
          filter_upwards [hunit] with y hy hmem
          exact ⟨hmem.2.1, hinterval y hy hmem.2.2, by rw [hquad]; exact hmem.1.trans hradius⟩
        have hraw := hlocal g lo hi b (13 * a) (le_max_left _ _) horder (min_le_left _ _)
          (by linarith) hsmall hcenter (by simp [b]; positivity)
        have hlen : hi - lo + h ≤ 2 * h := by
          have hl := le_max_right (0 : ℝ) ((u : ℝ) * h)
          have hu := min_le_right (1 : ℝ) ((u : ℝ) * h + h)
          change hi ≤ _ at hu
          change _ ≤ lo at hl
          linarith
        have hthirteen : (13 : ℝ) ^ d ≤ 13 := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 13) hd1
        have hrd : (13 * a) ^ d ≤ 13 * a ^ d := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 13) ha.le]
          exact mul_le_mul_of_nonneg_right hthirteen (Real.rpow_nonneg ha.le _)
        calc
          _ ≤ C * (hi - lo + h) * W g * (13 * a) ^ d := hle.trans hraw
          _ ≤ C * (2 * h) * W g * (13 * a ^ d) := by gcongr
          _ = 26 * C * h * W g * a ^ d := by ring
          _ ≤ _ := by gcongr
      · have heq : ({y | |quadratic (coef y) (time y) - a * (j : ℝ)| ≤
            10 * a + 3 * K * h} ∩ {y | group y = g ∧ ⌊time y / h⌋ = u}) =ᵐ[μ] ∅ := by
          filter_upwards [hvalue] with y hy
          apply propext
          constructor
          · intro hmem
            have hbj : |a * (j : ℝ)| ≤ B + 13 * a := by
              calc
                _ = |quadratic (coef y) (time y) -
                    (quadratic (coef y) (time y) - a * (j : ℝ))| := by congr 1; ring
                _ ≤ |quadratic (coef y) (time y)| +
                    |quadratic (coef y) (time y) - a * (j : ℝ)| := abs_sub _ _
                _ ≤ B + (10 * a + 3 * K * h) := add_le_add hy hmem.1
                _ ≤ _ := add_le_add le_rfl hradius
            exact hcenter (hbnorm.trans (hbj.trans (by linarith)))
          · intro hempty
            exact hempty.elim
        rw [measureReal_congr heq, measureReal_empty]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hh.le) (hW g)) (Real.rpow_nonneg ha.le _)
    · have heq : ({y | |quadratic (coef y) (time y) - a * (j : ℝ)| ≤
          10 * a + 3 * K * h} ∩ {y | group y = g ∧ ⌊time y / h⌋ = u}) =ᵐ[μ] ∅ := by
        filter_upwards [hunit] with y hy
        apply propext
        constructor
        · intro hmem
          exact horder (le_trans (hinterval y hy hmem.2.2).1 (hinterval y hy hmem.2.2).2)
        · intro hempty
          exact hempty.elim
      rw [measureReal_congr heq, measureReal_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hh.le) (hW g)) (Real.rpow_nonneg ha.le _)

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
