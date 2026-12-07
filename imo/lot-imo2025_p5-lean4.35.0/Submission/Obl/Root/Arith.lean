import ChallengeDeps

/-!
# IMO 2025 Problem 5: elementary estimates

Elementary real inequalities used in the analysis of the game.
-/

open Imo2025P5
open scoped BigOperators

namespace Submission.Obl.Root

lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt2_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2

/-- For `0 ≤ a ≤ √2`, the sum `a + √(2 - a²)` is at least `√2`. -/
lemma add_sqrt_ge (a : ℝ) (h0 : 0 ≤ a) (h2 : a ≤ Real.sqrt 2) :
    Real.sqrt 2 ≤ a + Real.sqrt (2 - a^2) := by
  have ha2 : a^2 ≤ 2 := by
    have h1 : a^2 ≤ (Real.sqrt 2)^2 := by
      rw [sq_le_sq, abs_of_nonneg h0, abs_of_nonneg sqrt2_nonneg]
      exact h2
    rwa [sqrt2_sq] at h1
  have hs0 : 0 ≤ Real.sqrt (2 - a^2) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (2 - a^2))^2 = 2 - a^2 := Real.sq_sqrt (by linarith)
  have key : (Real.sqrt 2)^2 ≤ (a + Real.sqrt (2 - a^2))^2 := by
    rw [sqrt2_sq]
    nlinarith [hs2, hs0, h0, mul_nonneg h0 hs0]
  have h3 : 0 ≤ a + Real.sqrt (2 - a^2) := by linarith
  rw [sq_le_sq] at key
  rwa [abs_of_nonneg sqrt2_nonneg, abs_of_nonneg h3] at key

/-- For `0 ≤ a ≤ √2`, we have `a² + (√2 - a)² ≤ 2`. -/
lemma mirror_sq_le (a : ℝ) (h0 : 0 ≤ a) (h2 : a ≤ Real.sqrt 2) :
    a^2 + (Real.sqrt 2 - a)^2 ≤ 2 := by
  have h := sqrt2_sq
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h2)]

/-- Cauchy-Schwarz for a finite sum. -/
lemma sq_sum_range_le (b : ℕ → ℝ) (J : ℕ) :
    (∑ i ∈ Finset.range J, b i)^2 ≤ (J:ℝ) * ∑ i ∈ Finset.range J, (b i)^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.range J) (f := b)
  simpa using h

/-- The quadratic lower bound used for the dumping strategy. -/
lemma min_bound (J : ℕ) (hJ : 0 < J) (c s : ℝ) :
    c^2 * (2*(J:ℝ)+1)^2 / ((J:ℝ)+1) ≤ (c*(2*(J:ℝ)+1) - s)^2 + s^2 / (J:ℝ) := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hJ1 : (0:ℝ) < (J:ℝ) + 1 := by linarith
  have key : (c*(2*(J:ℝ)+1))^2 ≤ ((J:ℝ)+1) * ((c*(2*(J:ℝ)+1) - s)^2 + s^2/(J:ℝ)) := by
    have h := sq_nonneg ((J:ℝ) * (c*(2*(J:ℝ)+1) - s) - s)
    field_simp
    nlinarith [h]
  rw [div_le_iff₀ hJ1]
  nlinarith [key]

/-- For `c > √2/2` there is `J` with `√2 (J+1) < c (2J+1)`. -/
lemma exists_large (c : ℝ) (hc : Real.sqrt 2 / 2 < c) :
    ∃ J : ℕ, 0 < J ∧ Real.sqrt 2 * ((J:ℝ)+1) < c * (2*(J:ℝ)+1) := by
  have hpos : 0 < 2*c - Real.sqrt 2 := by linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 1 ((Real.sqrt 2 - c)/(2*c - Real.sqrt 2)))
  have hJ1 : (1:ℝ) ≤ J := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hJ)
  have hJ2 : (Real.sqrt 2 - c)/(2*c - Real.sqrt 2) < J := lt_of_le_of_lt (le_max_right _ _) hJ
  have hJpos : (0:ℝ) < J := by linarith
  have hmul : Real.sqrt 2 - c < J * (2*c - Real.sqrt 2) := by
    rw [div_lt_iff₀ hpos] at hJ2
    linarith
  refine ⟨J, by exact_mod_cast hJpos, ?_⟩
  nlinarith [hmul]

/-- For `c < √2/2` there is `J` with `c (2J+1) < √2 J`. -/
lemma exists_large' (c : ℝ) (hc : c < Real.sqrt 2 / 2) :
    ∃ J : ℕ, 0 < J ∧ c * (2*(J:ℝ)+1) < Real.sqrt 2 * (J:ℝ) := by
  have hpos : 0 < Real.sqrt 2 - 2*c := by linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (max 1 (c/(Real.sqrt 2 - 2*c)))
  have hJ1 : (1:ℝ) ≤ J := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hJ)
  have hJ2 : c/(Real.sqrt 2 - 2*c) < J := lt_of_le_of_lt (le_max_right _ _) hJ
  have hJpos : (0:ℝ) < J := by linarith
  have hmul : c < J * (Real.sqrt 2 - 2*c) := by
    rw [div_lt_iff₀ hpos] at hJ2
    linarith
  refine ⟨J, by exact_mod_cast hJpos, ?_⟩
  nlinarith [hmul]

end Submission.Obl.Root
