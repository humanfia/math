import Mathlib

noncomputable section

private def putnam_1993_a1_curve (x : ℝ) : ℝ :=
  2 * x - 3 * x ^ 3

private def putnam_1993_a1_lower : ℝ :=
  (Real.sqrt 3 - 1) / 3

private def putnam_1993_a1_q (x : ℝ) : ℝ :=
  9 * x ^ 2 + 6 * x - 2

private def putnam_1993_a1_antideriv (x : ℝ) : ℝ :=
  x ^ 2 - (3 / 4) * x ^ 4 - (4 / 9) * x

private lemma putnam_1993_a1_continuous_curve_sub :
    Continuous fun x : ℝ => putnam_1993_a1_curve x - 4 / 9 := by
  unfold putnam_1993_a1_curve
  continuity

private lemma putnam_1993_a1_continuous_left_max :
    Continuous fun x : ℝ =>
      max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0 := by
  unfold putnam_1993_a1_curve
  continuity

private lemma putnam_1993_a1_continuous_right_max :
    Continuous fun x : ℝ =>
      max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0 := by
  unfold putnam_1993_a1_curve
  continuity

private lemma putnam_1993_a1_lower_pos :
    0 < putnam_1993_a1_lower := by
  unfold putnam_1993_a1_lower
  have hs : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

private lemma putnam_1993_a1_lower_lt_peak :
    putnam_1993_a1_lower < Real.sqrt 2 / 3 := by
  unfold putnam_1993_a1_lower
  have hs : Real.sqrt 3 < Real.sqrt 2 + 1 := by
    have hnon : 0 ≤ Real.sqrt 2 + 1 := by
      nlinarith [Real.sqrt_nonneg 2]
    rw [Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 3) hnon]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_nonneg 2]
  nlinarith

private lemma putnam_1993_a1_peak_lt_upper :
    Real.sqrt 2 / 3 < (2 / 3 : ℝ) := by
  have hs : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith

private lemma putnam_1993_a1_upper_lt_root :
    (2 / 3 : ℝ) < Real.sqrt 6 / 3 := by
  have hs : (2 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith

private lemma putnam_1993_a1_lower_le_upper :
    putnam_1993_a1_lower ≤ (2 / 3 : ℝ) :=
  (putnam_1993_a1_lower_lt_peak.trans putnam_1993_a1_peak_lt_upper).le

private lemma putnam_1993_a1_solution_lt_peak_value :
    (4 / 9 : ℝ) < (4 * Real.sqrt 2) / 9 := by
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

private lemma putnam_1993_a1_q_nonpos_of_le_lower {x : ℝ}
    (hx0 : 0 ≤ x) (hxl : x ≤ putnam_1993_a1_lower) :
    putnam_1993_a1_q x ≤ 0 := by
  unfold putnam_1993_a1_q putnam_1993_a1_lower at *
  have hle : 3 * x + 1 ≤ Real.sqrt 3 := by
    nlinarith
  have hnon : 0 ≤ 3 * x + 1 := by
    nlinarith
  have hsquare : (3 * x + 1) ^ 2 ≤ (Real.sqrt 3) ^ 2 :=
    (sq_le_sq₀ hnon (Real.sqrt_nonneg 3)).2 hle
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  nlinarith

private lemma putnam_1993_a1_q_nonneg_of_lower_le {x : ℝ}
    (hlx : putnam_1993_a1_lower ≤ x) :
    0 ≤ putnam_1993_a1_q x := by
  unfold putnam_1993_a1_q putnam_1993_a1_lower at *
  have hle : Real.sqrt 3 ≤ 3 * x + 1 := by
    nlinarith
  have hnon : 0 ≤ 3 * x + 1 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hsquare : (Real.sqrt 3) ^ 2 ≤ (3 * x + 1) ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg 3) hnon).2 hle
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  nlinarith

private lemma putnam_1993_a1_curve_sub_solution_eq (x : ℝ) :
    putnam_1993_a1_curve x - 4 / 9 =
      ((2 - 3 * x) * putnam_1993_a1_q x) / 9 := by
  unfold putnam_1993_a1_curve putnam_1993_a1_q
  ring

private lemma putnam_1993_a1_curve_sub_solution_nonpos_of_mem_Icc_lower
    (x : ℝ) (hx : x ∈ Set.Icc 0 putnam_1993_a1_lower) :
    putnam_1993_a1_curve x - 4 / 9 ≤ 0 := by
  rw [putnam_1993_a1_curve_sub_solution_eq]
  have hfac : 0 ≤ 2 - 3 * x := by
    nlinarith [hx.2, putnam_1993_a1_lower_le_upper]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hfac
      (putnam_1993_a1_q_nonpos_of_le_lower hx.1 hx.2))
    (by norm_num)

private lemma putnam_1993_a1_curve_sub_solution_nonneg_of_mem_Icc_lower_upper
    (x : ℝ) (hx : x ∈ Set.Icc putnam_1993_a1_lower (2 / 3 : ℝ)) :
    0 ≤ putnam_1993_a1_curve x - 4 / 9 := by
  rw [putnam_1993_a1_curve_sub_solution_eq]
  have hfac : 0 ≤ 2 - 3 * x := by
    nlinarith [hx.2]
  exact div_nonneg
    (mul_nonneg hfac (putnam_1993_a1_q_nonneg_of_lower_le hx.1))
    (by norm_num)

private lemma putnam_1993_a1_curve_sub_solution_nonpos_of_mem_Icc_upper_root
    (x : ℝ) (hx : x ∈ Set.Icc (2 / 3 : ℝ) (Real.sqrt 6 / 3)) :
    putnam_1993_a1_curve x - 4 / 9 ≤ 0 := by
  rw [putnam_1993_a1_curve_sub_solution_eq]
  have hfac : 2 - 3 * x ≤ 0 := by
    nlinarith [hx.1]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hfac
      (putnam_1993_a1_q_nonneg_of_lower_le
        (le_trans putnam_1993_a1_lower_le_upper hx.1)))
    (by norm_num)

private lemma putnam_1993_a1_antideriv_hasDerivAt (x : ℝ) :
    HasDerivAt putnam_1993_a1_antideriv
      (putnam_1993_a1_curve x - 4 / 9) x := by
  unfold putnam_1993_a1_antideriv putnam_1993_a1_curve
  have hderiv := (((hasDerivAt_id x).pow 2).sub
    (((hasDerivAt_const (x := x) (c := (3 / 4 : ℝ))).mul
      ((hasDerivAt_id x).pow 4)))).sub
    (((hasDerivAt_const (x := x) (c := (4 / 9 : ℝ))).mul
      (hasDerivAt_id x)))
  convert hderiv using 1
  all_goals (try funext y) <;>
    (try simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, id_eq, id]) <;>
    (try norm_num) <;> (try ring)

private lemma putnam_1993_a1_signed_integral_zero :
    (∫ x in (0 : ℝ)..(2 / 3 : ℝ),
      putnam_1993_a1_curve x - 4 / 9) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => putnam_1993_a1_antideriv_hasDerivAt x)
    (putnam_1993_a1_continuous_curve_sub.intervalIntegrable _ _)]
  norm_num [putnam_1993_a1_antideriv]

private lemma putnam_1993_a1_setIntegral_Ioo_eq_intervalIntegral
    {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in Set.Ioo a b, g x) = ∫ x in a..b, g x := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo (f := g) (x := a) (y := b)]
  rw [← intervalIntegral.integral_of_le hab]

private lemma putnam_1993_a1_left_interval_eq :
    (∫ x in (0 : ℝ)..(Real.sqrt 2 / 3),
      max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0) =
      -∫ x in (0 : ℝ)..putnam_1993_a1_lower,
        putnam_1993_a1_curve x - 4 / 9 := by
  have h0l : (0 : ℝ) ≤ putnam_1993_a1_lower :=
    putnam_1993_a1_lower_pos.le
  have hlp : putnam_1993_a1_lower ≤ Real.sqrt 2 / 3 :=
    putnam_1993_a1_lower_lt_peak.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (putnam_1993_a1_continuous_left_max.intervalIntegrable
      (μ := MeasureTheory.volume) (0 : ℝ) putnam_1993_a1_lower)
    (putnam_1993_a1_continuous_left_max.intervalIntegrable (μ := MeasureTheory.volume)
      putnam_1993_a1_lower (Real.sqrt 2 / 3))
  have hfirst :
      (∫ x in (0 : ℝ)..putnam_1993_a1_lower,
        max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0) =
        ∫ x in (0 : ℝ)..putnam_1993_a1_lower,
          (4 / 9 : ℝ) - putnam_1993_a1_curve x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxI : x ∈ Set.Icc 0 putnam_1993_a1_lower := by
      simpa [Set.uIcc_of_le h0l] using hx
    have hcurve :=
      putnam_1993_a1_curve_sub_solution_nonpos_of_mem_Icc_lower x hxI
    have hnonneg : 0 ≤ (4 / 9 : ℝ) - putnam_1993_a1_curve x := by
      linarith
    exact max_eq_left hnonneg
  have hsecond :
      (∫ x in putnam_1993_a1_lower..(Real.sqrt 2 / 3),
        max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0) = 0 := by
    calc
      (∫ x in putnam_1993_a1_lower..(Real.sqrt 2 / 3),
        max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0)
          = ∫ x in putnam_1993_a1_lower..(Real.sqrt 2 / 3), (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              have hxI : x ∈ Set.Icc putnam_1993_a1_lower
                  (Real.sqrt 2 / 3) := by
                simpa [Set.uIcc_of_le hlp] using hx
              have hcurve :=
                putnam_1993_a1_curve_sub_solution_nonneg_of_mem_Icc_lower_upper
                  x ⟨hxI.1, le_trans hxI.2 putnam_1993_a1_peak_lt_upper.le⟩
              have hnonpos :
                  (4 / 9 : ℝ) - putnam_1993_a1_curve x ≤ 0 := by
                linarith
              exact max_eq_right hnonpos
      _ = 0 := intervalIntegral.integral_zero
  have hneg :
      (∫ x in (0 : ℝ)..putnam_1993_a1_lower,
        (4 / 9 : ℝ) - putnam_1993_a1_curve x) =
        -∫ x in (0 : ℝ)..putnam_1993_a1_lower,
          putnam_1993_a1_curve x - 4 / 9 := by
    calc
      (∫ x in (0 : ℝ)..putnam_1993_a1_lower,
        (4 / 9 : ℝ) - putnam_1993_a1_curve x)
          = ∫ x in (0 : ℝ)..putnam_1993_a1_lower,
              -(putnam_1993_a1_curve x - 4 / 9) := by
              apply intervalIntegral.integral_congr
              intro x hx
              ring
      _ = -∫ x in (0 : ℝ)..putnam_1993_a1_lower,
          putnam_1993_a1_curve x - 4 / 9 := by
          rw [intervalIntegral.integral_neg]
  calc
    (∫ x in (0 : ℝ)..(Real.sqrt 2 / 3),
      max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0)
        = (∫ x in (0 : ℝ)..putnam_1993_a1_lower,
            max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0) +
          (∫ x in putnam_1993_a1_lower..(Real.sqrt 2 / 3),
            max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0) := hsplit.symm
    _ = (∫ x in (0 : ℝ)..putnam_1993_a1_lower,
          (4 / 9 : ℝ) - putnam_1993_a1_curve x) := by
          rw [hfirst, hsecond, add_zero]
    _ = -∫ x in (0 : ℝ)..putnam_1993_a1_lower,
        putnam_1993_a1_curve x - 4 / 9 := hneg

private lemma putnam_1993_a1_right_interval_eq :
    (∫ x in (0 : ℝ)..(Real.sqrt 6 / 3),
      max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) =
      ∫ x in putnam_1993_a1_lower..(2 / 3 : ℝ),
        putnam_1993_a1_curve x - 4 / 9 := by
  have h0l : (0 : ℝ) ≤ putnam_1993_a1_lower :=
    putnam_1993_a1_lower_pos.le
  have hlu : putnam_1993_a1_lower ≤ (2 / 3 : ℝ) :=
    putnam_1993_a1_lower_le_upper
  have hur : (2 / 3 : ℝ) ≤ Real.sqrt 6 / 3 :=
    putnam_1993_a1_upper_lt_root.le
  have hsplit0u := intervalIntegral.integral_add_adjacent_intervals
    (putnam_1993_a1_continuous_right_max.intervalIntegrable
      (μ := MeasureTheory.volume) (0 : ℝ) putnam_1993_a1_lower)
    (putnam_1993_a1_continuous_right_max.intervalIntegrable (μ := MeasureTheory.volume)
      putnam_1993_a1_lower (2 / 3 : ℝ))
  have hsplitur := intervalIntegral.integral_add_adjacent_intervals
    (putnam_1993_a1_continuous_right_max.intervalIntegrable
      (μ := MeasureTheory.volume) (0 : ℝ) (2 / 3 : ℝ))
    (putnam_1993_a1_continuous_right_max.intervalIntegrable (μ := MeasureTheory.volume)
      (2 / 3 : ℝ) (Real.sqrt 6 / 3))
  have hzero0 :
      (∫ x in (0 : ℝ)..putnam_1993_a1_lower,
        max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) = 0 := by
    calc
      (∫ x in (0 : ℝ)..putnam_1993_a1_lower,
        max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0)
          = ∫ x in (0 : ℝ)..putnam_1993_a1_lower, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              have hxI : x ∈ Set.Icc 0 putnam_1993_a1_lower := by
                simpa [Set.uIcc_of_le h0l] using hx
              have hcurve :=
                putnam_1993_a1_curve_sub_solution_nonpos_of_mem_Icc_lower x hxI
              exact max_eq_right hcurve
      _ = 0 := intervalIntegral.integral_zero
  have hmiddle :
      (∫ x in putnam_1993_a1_lower..(2 / 3 : ℝ),
        max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) =
        ∫ x in putnam_1993_a1_lower..(2 / 3 : ℝ),
          putnam_1993_a1_curve x - 4 / 9 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxI : x ∈ Set.Icc putnam_1993_a1_lower (2 / 3 : ℝ) := by
      simpa [Set.uIcc_of_le hlu] using hx
    have hcurve :=
      putnam_1993_a1_curve_sub_solution_nonneg_of_mem_Icc_lower_upper x hxI
    exact max_eq_left hcurve
  have hzero2 :
      (∫ x in (2 / 3 : ℝ)..(Real.sqrt 6 / 3),
        max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) = 0 := by
    calc
      (∫ x in (2 / 3 : ℝ)..(Real.sqrt 6 / 3),
        max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0)
          = ∫ x in (2 / 3 : ℝ)..(Real.sqrt 6 / 3), (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              have hxI : x ∈ Set.Icc (2 / 3 : ℝ) (Real.sqrt 6 / 3) := by
                simpa [Set.uIcc_of_le hur] using hx
              have hcurve :=
                putnam_1993_a1_curve_sub_solution_nonpos_of_mem_Icc_upper_root x hxI
              exact max_eq_right hcurve
      _ = 0 := intervalIntegral.integral_zero
  calc
    (∫ x in (0 : ℝ)..(Real.sqrt 6 / 3),
      max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0)
        = (∫ x in (0 : ℝ)..(2 / 3 : ℝ),
            max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) +
          (∫ x in (2 / 3 : ℝ)..(Real.sqrt 6 / 3),
            max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) := hsplitur.symm
    _ = ((∫ x in (0 : ℝ)..putnam_1993_a1_lower,
            max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) +
          (∫ x in putnam_1993_a1_lower..(2 / 3 : ℝ),
            max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0)) +
          (∫ x in (2 / 3 : ℝ)..(Real.sqrt 6 / 3),
            max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) := by
          rw [hsplit0u]
    _ = ∫ x in putnam_1993_a1_lower..(2 / 3 : ℝ),
        putnam_1993_a1_curve x - 4 / 9 := by
        rw [hzero0, hmiddle, hzero2]
        ring

private lemma putnam_1993_a1_interval_area_eq :
    (∫ x in (0 : ℝ)..(Real.sqrt 2 / 3),
      max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0) =
      (∫ x in (0 : ℝ)..(Real.sqrt 6 / 3),
        max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0) := by
  rw [putnam_1993_a1_left_interval_eq, putnam_1993_a1_right_interval_eq]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (putnam_1993_a1_continuous_curve_sub.intervalIntegrable
      (μ := MeasureTheory.volume) (0 : ℝ) putnam_1993_a1_lower)
    (putnam_1993_a1_continuous_curve_sub.intervalIntegrable (μ := MeasureTheory.volume)
      putnam_1993_a1_lower (2 / 3 : ℝ))
  have hsum :
      (∫ x in (0 : ℝ)..putnam_1993_a1_lower,
        putnam_1993_a1_curve x - 4 / 9) +
      (∫ x in putnam_1993_a1_lower..(2 / 3 : ℝ),
        putnam_1993_a1_curve x - 4 / 9) = 0 := by
    rw [hsplit]
    exact putnam_1993_a1_signed_integral_zero
  linarith

noncomputable abbrev putnam_1993_a1_solution : ℝ := 4 / 9
-- 4 / 9
/--
The horizontal line $y=c$ intersects the curve $y=2x-3x^3$ in the first quadrant as in the figure. Find $c$ so that the areas of the two shaded regions are equal. [Figure not included. The first region is bounded by the $y$-axis, the line $y=c$ and the curve; the other lies under the curve and above the line $y=c$ between their two points of intersection.]
-/
theorem putnam_1993_a1
: 0 < putnam_1993_a1_solution ∧ putnam_1993_a1_solution < (4 * Real.sqrt 2) / 9 ∧ (∫ x in Set.Ioo 0 ((Real.sqrt 2) / 3), max (putnam_1993_a1_solution - (2 * x - 3 * x ^ 3)) 0) = (∫ x in Set.Ioo 0 ((Real.sqrt 6) / 3), max ((2 * x - 3 * x ^ 3) - putnam_1993_a1_solution) 0) :=
by
  unfold putnam_1993_a1_solution
  refine ⟨by norm_num, putnam_1993_a1_solution_lt_peak_value, ?_⟩
  change
    (∫ x in Set.Ioo 0 (Real.sqrt 2 / 3),
      max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0) =
      (∫ x in Set.Ioo 0 (Real.sqrt 6 / 3),
        max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0)
  have h0peak : (0 : ℝ) ≤ Real.sqrt 2 / 3 := by
    nlinarith [Real.sqrt_nonneg 2]
  have h0root : (0 : ℝ) ≤ Real.sqrt 6 / 3 := by
    nlinarith [Real.sqrt_nonneg 6]
  rw [putnam_1993_a1_setIntegral_Ioo_eq_intervalIntegral
    (a := (0 : ℝ)) (b := Real.sqrt 2 / 3) h0peak
    (fun x => max ((4 / 9 : ℝ) - putnam_1993_a1_curve x) 0)]
  rw [putnam_1993_a1_setIntegral_Ioo_eq_intervalIntegral
    (a := (0 : ℝ)) (b := Real.sqrt 6 / 3) h0root
    (fun x => max (putnam_1993_a1_curve x - (4 / 9 : ℝ)) 0)]
  exact putnam_1993_a1_interval_area_eq
