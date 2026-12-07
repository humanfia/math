import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.kernel_quadratic_integral`

Layer-cake identity for the kernel `K a b = √(a + b) - √|a - b|`: the quadratic form
`∑ᵢ∑ⱼ cᵢ cⱼ K (aᵢ) (aⱼ)` equals the integral over `t > 0` of the Cauchy quadratic form of the
numbers `aᵢ - t` over the indices with `aᵢ > t`.

The proof computes, for one pair `(A, B)` with `A, B ≥ 0`,
`∫_{t>0} [t < A ∧ t < B] / √((A-t)+(B-t)) dt = √(A+B) - √|A-B|`
by the substitution `u = A + B - 2t` and the integral of the `rpow` `u^(-1/2)`, and then
interchanges the finite double sum with the integral.
-/

namespace Submission.Obl.kernel_quadratic_integral

open MeasureTheory intervalIntegral

/-- `1 / √x = x ^ (-(1/2))` for `0 ≤ x`. -/
lemma one_div_sqrt_eq_rpow_neg_half {x : ℝ} (hx : 0 ≤ x) :
    (1 : ℝ) / Real.sqrt x = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx]

/-- The layer-cake integrand of a pair has support `(0, min A B)`, where it equals
`(A + B - 2t) ^ (-(1/2))`. -/
lemma indicator_eq_if (A B : ℝ) :
    Set.EqOn
      (fun t : ℝ => if t < A ∧ t < B then (1 : ℝ) / Real.sqrt ((A - t) + (B - t)) else 0)
      (fun t : ℝ => (Set.Ioo (0 : ℝ) (min A B)).indicator
        (fun t : ℝ => (A + B - 2 * t) ^ (-(1 / 2 : ℝ))) t)
      (Set.Ioi (0 : ℝ)) := by
  intro t ht
  dsimp only
  have ht0 : (0 : ℝ) < t := ht
  by_cases h : t < A ∧ t < B
  · have htm : t < min A B := lt_min h.1 h.2
    rw [if_pos h, Set.indicator_apply, if_pos (Set.mem_Ioo.mpr ⟨ht0, htm⟩)]
    have hbase : (0 : ℝ) ≤ A + B - 2 * t := by linarith [h.1, h.2]
    rw [show (A - t) + (B - t) = A + B - 2 * t by ring,
      one_div_sqrt_eq_rpow_neg_half hbase]
  · have hmem : t ∉ Set.Ioo (0 : ℝ) (min A B) := by
      rw [Set.mem_Ioo]
      rintro ⟨-, htm⟩
      exact h ⟨lt_of_lt_of_le htm (min_le_left A B), lt_of_lt_of_le htm (min_le_right A B)⟩
    rw [if_neg h, Set.indicator_apply, if_neg hmem]

/-- Pointwise layer-cake identity for one pair with `A, B ≥ 0`. -/
lemma integral_pair (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∫ t : ℝ in Set.Ioi 0,
        (if t < A ∧ t < B then (1 : ℝ) / Real.sqrt ((A - t) + (B - t)) else 0)
      = Real.sqrt (A + B) - Real.sqrt |A - B| := by
  set m : ℝ := min A B with hm
  have hm0 : 0 ≤ m := le_min hA hB
  rw [setIntegral_congr_fun measurableSet_Ioi (indicator_eq_if A B)]
  -- the indicator is supported in `(0, m) ⊆ (0, ∞)`
  have hsupport : ∫ t : ℝ in Set.Ioi 0,
      (Set.Ioo (0 : ℝ) m).indicator (fun t : ℝ => (A + B - 2 * t) ^ (-(1 / 2 : ℝ))) t
      = ∫ t : ℝ in Set.Ioo (0 : ℝ) m, (A + B - 2 * t) ^ (-(1 / 2 : ℝ)) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
    rw [Set.mem_Ioi, not_lt] at hx
    have hmem : x ∉ Set.Ioo (0 : ℝ) m := by
      rw [Set.mem_Ioo]
      exact fun h => absurd h.1 (not_lt.mpr hx)
    rw [Set.indicator_apply, if_neg hmem]
  rw [hsupport]
  -- turn the set integral into an interval integral
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm0]
  -- substitute `u = A + B - 2t`
  have hsub : ∫ t : ℝ in (0 : ℝ)..m, (A + B - 2 * t) ^ (-(1 / 2 : ℝ))
      = (2 : ℝ)⁻¹ • ∫ u : ℝ in (A + B - 2 * m)..(A + B - 2 * 0), u ^ (-(1 / 2 : ℝ)) := by
    simpa using intervalIntegral.integral_comp_sub_mul (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ)))
      (a := (0 : ℝ)) (b := m) (c := (2 : ℝ)) (d := A + B) (by norm_num)
  rw [hsub]
  have hAbs : A + B - 2 * m = |A - B| := by
    rw [hm]
    rcases le_total A B with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]
      ring
  rw [hAbs, show (2 : ℝ) * 0 = 0 by norm_num, sub_zero]
  -- integrate `u ^ (-(1/2))`
  have hr : ∫ u : ℝ in |A - B|..(A + B), u ^ (-(1 / 2 : ℝ))
      = ((A + B) ^ ((-(1 / 2 : ℝ)) + 1) - (|A - B|) ^ ((-(1 / 2 : ℝ)) + 1)) /
          ((-(1 / 2 : ℝ)) + 1) :=
    integral_rpow (Or.inl (by norm_num))
  rw [hr, show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp only [smul_eq_mul]
  field_simp

/-- The singular quadratic integrand `(A + B - 2t) ^ (-(1/2))` is interval integrable on
`[0, min A B]` (for arbitrary real `A, B`). -/
lemma intervalIntegrable_quadratic (A B : ℝ) :
    IntervalIntegrable (fun t : ℝ => (A + B - 2 * t) ^ (-(1 / 2 : ℝ))) volume 0 (min A B) := by
  have hbase : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume (|A - B|) (A + B) :=
    intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun x : ℝ => (2 * x) ^ (-(1 / 2 : ℝ))) volume
      (|A - B| / 2) ((A + B) / 2) := by
    simpa using hbase.comp_mul_left (c := 2)
  have h3 : IntervalIntegrable (fun x : ℝ => (2 * ((A + B) / 2 - x)) ^ (-(1 / 2 : ℝ))) volume
      ((A + B) / 2 - |A - B| / 2) ((A + B) / 2 - (A + B) / 2) := by
    simpa using h2.comp_sub_left ((A + B) / 2)
  have hleft : (A + B) / 2 - |A - B| / 2 = min A B := by
    rcases le_total A B with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]
      ring
  have hright : (A + B) / 2 - (A + B) / 2 = (0 : ℝ) := by ring
  rw [hleft, hright] at h3
  have h4 : IntervalIntegrable (fun t : ℝ => (A + B - 2 * t) ^ (-(1 / 2 : ℝ))) volume
      (min A B) 0 :=
    h3.congr (fun x _ => by
      congr 1
      ring)
  exact h4.symm

/-- The indicator version of the singular quadratic integrand is integrable on `(0, ∞)`. -/
lemma integrableOn_indicator_quadratic (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IntegrableOn
      (fun t : ℝ => (Set.Ioo (0 : ℝ) (min A B)).indicator
        (fun t : ℝ => (A + B - 2 * t) ^ (-(1 / 2 : ℝ))) t)
      (Set.Ioi (0 : ℝ)) := by
  have hm0 : (0 : ℝ) ≤ min A B := le_min hA hB
  have hInt : IntegrableOn (fun t : ℝ => (A + B - 2 * t) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (0 : ℝ) (min A B)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hm0]
    exact intervalIntegrable_quadratic A B
  have hind : Integrable
      ((Set.Ioo (0 : ℝ) (min A B)).indicator
        (fun t : ℝ => (A + B - 2 * t) ^ (-(1 / 2 : ℝ)))) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact hInt
  exact hind.integrableOn

end Submission.Obl.kernel_quadratic_integral

open MeasureTheory
open Submission.Obl.kernel_quadratic_integral

theorem Submission.kernel_quadratic_integral : ∀ (n : ℕ) (a c : Fin n → ℝ), (∀ i, 0 ≤ a i) → ∑ i, ∑ j, c i * c j * (Real.sqrt (a i + a j) - Real.sqrt |a i - a j|) = ∫ t : ℝ in Set.Ioi 0, ∑ i, ∑ j, if t < a i ∧ t < a j then c i * c j / Real.sqrt ((a i - t) + (a j - t)) else 0 := by
  intro n a c ha
  -- integrability of the base pair integrand
  have hbase : ∀ i j : Fin n, IntegrableOn
      (fun t : ℝ =>
        if t < a i ∧ t < a j then (1 : ℝ) / Real.sqrt ((a i - t) + (a j - t)) else 0)
      (Set.Ioi (0 : ℝ)) := by
    intro i j
    exact (integrableOn_indicator_quadratic (a i) (a j) (ha i) (ha j)).congr_fun
      (indicator_eq_if (a i) (a j)).symm measurableSet_Ioi
  -- integrability of each summed pair term
  have hint : ∀ i j : Fin n, IntegrableOn
      (fun t : ℝ =>
        if t < a i ∧ t < a j then c i * c j / Real.sqrt ((a i - t) + (a j - t)) else 0)
      (Set.Ioi (0 : ℝ)) := by
    intro i j
    have hEq : (fun t : ℝ =>
          if t < a i ∧ t < a j then c i * c j / Real.sqrt ((a i - t) + (a j - t)) else 0)
        = fun t : ℝ => (c i * c j) *
            (if t < a i ∧ t < a j then
              (1 : ℝ) / Real.sqrt ((a i - t) + (a j - t)) else 0) := by
      funext t
      by_cases h : t < a i ∧ t < a j
      · rw [if_pos h, if_pos h, div_eq_mul_one_div]
      · rw [if_neg h, if_neg h, mul_zero]
    rw [hEq]
    exact (hbase i j).const_mul (c i * c j)
  -- value of each summed pair integral
  have hval : ∀ i j : Fin n,
      ∫ t : ℝ in Set.Ioi 0,
          (if t < a i ∧ t < a j then c i * c j / Real.sqrt ((a i - t) + (a j - t)) else 0)
        = c i * c j * (Real.sqrt (a i + a j) - Real.sqrt |a i - a j|) := by
    intro i j
    have hEq : (fun t : ℝ =>
          if t < a i ∧ t < a j then c i * c j / Real.sqrt ((a i - t) + (a j - t)) else 0)
        = fun t : ℝ => (c i * c j) *
            (if t < a i ∧ t < a j then
              (1 : ℝ) / Real.sqrt ((a i - t) + (a j - t)) else 0) := by
      funext t
      by_cases h : t < a i ∧ t < a j
      · rw [if_pos h, if_pos h, div_eq_mul_one_div]
      · rw [if_neg h, if_neg h, mul_zero]
    rw [hEq, MeasureTheory.integral_const_mul,
      integral_pair (a i) (a j) (ha i) (ha j)]
  -- interchange the finite double sum with the integral
  have hsum : ∫ t : ℝ in Set.Ioi 0,
        ∑ i : Fin n, ∑ j : Fin n,
          (if t < a i ∧ t < a j then c i * c j / Real.sqrt ((a i - t) + (a j - t)) else 0)
      = ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * (Real.sqrt (a i + a j) - Real.sqrt |a i - a j|) := by
    rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin n))]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [MeasureTheory.integral_finsetSum (Finset.univ : Finset (Fin n))]
      · exact Finset.sum_congr rfl (fun j _ => hval i j)
      · intro j _
        exact hint i j
    · intro i _
      exact integrable_finsetSum (Finset.univ : Finset (Fin n)) (fun j _ => hint i j)
  exact hsum.symm
