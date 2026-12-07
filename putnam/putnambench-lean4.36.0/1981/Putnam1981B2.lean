import Mathlib

open Topology Filter Set Polynomial Function

noncomputable abbrev putnam_1981_b2_solution : ℝ := 12 - 8 * Real.sqrt 2
-- 12 - 8 * Real.sqrt 2

private lemma putnam_1981_b2_two_mul_sqrt_mul_le_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * Real.sqrt (x * y) ≤ x + y := by
  rw [Real.sqrt_mul hx]
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]

private lemma putnam_1981_b2_four_sqrt_two_le_sum_of_mul_eq_four {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hprod : a * b * c * d = 4) :
    4 * Real.sqrt 2 ≤ a + b + c + d := by
  have hab : 2 * Real.sqrt (a * b) ≤ a + b :=
    putnam_1981_b2_two_mul_sqrt_mul_le_add a b ha hb
  have hcd : 2 * Real.sqrt (c * d) ≤ c + d :=
    putnam_1981_b2_two_mul_sqrt_mul_le_add c d hc hd
  have hpq : Real.sqrt (a * b) * Real.sqrt (c * d) = 2 := by
    have habnon : 0 ≤ a * b := mul_nonneg ha hb
    rw [← Real.sqrt_mul habnon]
    have hmul : (a * b) * (c * d) = 4 := by
      nlinarith [hprod]
    rw [hmul]
    norm_num
  have hmid : 2 * Real.sqrt 2 ≤ Real.sqrt (a * b) + Real.sqrt (c * d) := by
    simpa [hpq] using
      putnam_1981_b2_two_mul_sqrt_mul_le_add (Real.sqrt (a * b)) (Real.sqrt (c * d))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

private lemma putnam_1981_b2_solution_sq :
    (12 - 8 * Real.sqrt 2 : ℝ) = 4 * (Real.sqrt 2 - 1)^2 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  nlinarith

private lemma putnam_1981_b2_tangent (x : ℝ) :
    (Real.sqrt 2 - 1)^2 + 2 * (Real.sqrt 2 - 1) * (x - Real.sqrt 2) ≤
      (x - 1)^2 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  nlinarith [sq_nonneg (x - Real.sqrt 2)]

private lemma putnam_1981_b2_sqrt_two_ge_one : 1 ≤ Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hnon := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

private lemma putnam_1981_b2_sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hnon := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

private lemma putnam_1981_b2_ratio_bound {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hprod : a * b * c * d = 4) :
    (12 - 8 * Real.sqrt 2 : ℝ) ≤
      (a - 1)^2 + (b - 1)^2 + (c - 1)^2 + (d - 1)^2 := by
  have hsum : 4 * Real.sqrt 2 ≤ a + b + c + d :=
    putnam_1981_b2_four_sqrt_two_le_sum_of_mul_eq_four ha hb hc hd hprod
  have hcoef : 0 ≤ 2 * (Real.sqrt 2 - 1) := by
    nlinarith [putnam_1981_b2_sqrt_two_ge_one]
  have hnonneg : 0 ≤ 2 * (Real.sqrt 2 - 1) * ((a + b + c + d) - 4 * Real.sqrt 2) := by
    exact mul_nonneg hcoef (sub_nonneg.mpr hsum)
  have ha' := putnam_1981_b2_tangent a
  have hb' := putnam_1981_b2_tangent b
  have hc' := putnam_1981_b2_tangent c
  have hd' := putnam_1981_b2_tangent d
  rw [putnam_1981_b2_solution_sq]
  nlinarith

/--
Determine the minimum value attained by $$(r - 1)^2 + (\frac{s}{r} - 1)^2 + (\frac{t}{s} - 1)^2 + (\frac{4}{t} - 1)^2$$ across all choices of real $r$, $s$, and $t$ that satisfy $1 \le r \le s \le t \le 4$.
-/
theorem putnam_1981_b2
    (P : ℝ × ℝ × ℝ → Prop)
    (hP : P = fun (r, s, t) => 1 ≤ r ∧ r ≤ s ∧ s ≤ t ∧ t ≤ 4)
    (f : ℝ × ℝ × ℝ → ℝ)
    (hf : f = fun (r, s, t) => (r - 1)^2 + (s/r - 1)^2 + (t/s - 1)^2 + (4/t - 1)^2) :
    IsLeast {y | ∃ r s t, P (r, s, t) ∧ f (r, s, t) = y} putnam_1981_b2_solution :=
  by
  subst P
  subst f
  constructor
  · refine ⟨Real.sqrt 2, 2, 2 * Real.sqrt 2, ?_, ?_⟩
    · constructor
      · exact putnam_1981_b2_sqrt_two_ge_one
      constructor
      · exact putnam_1981_b2_sqrt_two_le_two
      constructor
      · nlinarith [putnam_1981_b2_sqrt_two_ge_one]
      · nlinarith [putnam_1981_b2_sqrt_two_le_two]
    · have hsne : Real.sqrt 2 ≠ 0 :=
        (Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)).ne'
      have htwo_div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
        field_simp [hsne]
        exact (Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)).symm
      have hfour_div : (4 : ℝ) / (2 * Real.sqrt 2) = Real.sqrt 2 := by
        field_simp [hsne]
        have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
        nlinarith
      calc
        (Real.sqrt 2 - 1)^2 + (2 / Real.sqrt 2 - 1)^2 +
            (2 * Real.sqrt 2 / 2 - 1)^2 + (4 / (2 * Real.sqrt 2) - 1)^2
            = 4 * (Real.sqrt 2 - 1)^2 := by
              rw [htwo_div, hfour_div]
              ring
        _ = putnam_1981_b2_solution := by
              rw [putnam_1981_b2_solution, putnam_1981_b2_solution_sq]
  · intro y hy
    rcases hy with ⟨r, s, t, hconstraints, hyval⟩
    rcases hconstraints with ⟨hr1, hrs, hst, ht4⟩
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hspos : 0 < s := lt_of_lt_of_le hrpos hrs
    have htpos : 0 < t := lt_of_lt_of_le hspos hst
    have hrnon : 0 ≤ r := hrpos.le
    have hsdiv_non : 0 ≤ s / r := div_nonneg hspos.le hrpos.le
    have htdiv_non : 0 ≤ t / s := div_nonneg htpos.le hspos.le
    have hfourdiv_non : 0 ≤ (4 : ℝ) / t := div_nonneg (by norm_num) htpos.le
    have hprod : r * (s / r) * (t / s) * ((4 : ℝ) / t) = 4 := by
      field_simp [hrpos.ne', hspos.ne', htpos.ne']
    have hbound := putnam_1981_b2_ratio_bound hrnon hsdiv_non htdiv_non hfourdiv_non hprod
    rw [← hyval]
    exact hbound
