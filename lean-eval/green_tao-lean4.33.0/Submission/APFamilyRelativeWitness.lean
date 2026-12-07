import Submission.APFamilyRelativeCount

namespace Submission.APFamilyRelativeWitness

noncomputable section

open scoped BigOperators

open Submission.FiniteAverage
open Submission.GeneralizedVonNeumann

lemma exists_positive_term_of_zmodAverage_pos {modulus : ℕ}
    (hModulus : 0 < modulus) {function : ZMod modulus → ℝ}
    (hAverage : 0 < zmodAverage hModulus function) :
    ∃ value, 0 < function value := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  unfold zmodAverage typeAverage at hAverage
  have hSum : 0 < ∑ value, function value :=
    pos_of_mul_pos_right hAverage (by positivity)
  by_contra hExists
  push Not at hExists
  exact (not_le_of_gt hSum) (Finset.sum_nonpos fun value _ => hExists value)

theorem exists_nontrivial_progression_of_positive_count
    {length modulus : ℕ} (hModulus : 0 < modulus)
    {weight : ZMod modulus → ℝ} (hWeightNonnegative : ∀ value, 0 ≤ weight value)
    (hCount : 0 < nontrivialWeightedProgressionCount hModulus length weight) :
    ∃ start step : ZMod modulus, step ≠ 0 ∧
      ∀ index : Fin length,
        0 < weight (start + (index.val : ZMod modulus) * step) := by
  unfold nontrivialWeightedProgressionCount zmodProductAverage at hCount
  obtain ⟨start, hStart⟩ :=
    exists_positive_term_of_zmodAverage_pos hModulus hCount
  obtain ⟨step, hStep⟩ :=
    exists_positive_term_of_zmodAverage_pos hModulus hStart
  have hStepNonzero : step ≠ 0 := by
    intro hStepZero
    simp [hStepZero] at hStep
  have hProduct : 0 < ∏ index : Fin length,
      weight (start + (index.val : ZMod modulus) * step) := by
    simpa only [if_neg hStepNonzero] using hStep
  refine ⟨start, step, hStepNonzero, ?_⟩
  intro index
  have hFactorNonzero :
      weight (start + (index.val : ZMod modulus) * step) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hProduct.ne') index (Finset.mem_univ index)
  exact lt_of_le_of_ne (hWeightNonnegative _) (Ne.symm hFactorNonzero)

end

end Submission.APFamilyRelativeWitness
