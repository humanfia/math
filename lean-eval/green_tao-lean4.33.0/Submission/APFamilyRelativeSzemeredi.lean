import Submission.APFamilyRelativeWitness

namespace Submission.APFamilyRelativeSzemeredi

noncomputable section

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APFamilyRelativeCount
open Submission.APFamilyRelativeWitness

theorem exists_relative_progression_parameters
    (rank : ℕ) (hRank : 0 < rank) {density : ℝ}
    (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ∃ modulusThreshold : ℕ, ∃ errorThreshold : ℝ, 0 < errorThreshold ∧
      ∀ (modulus : ℕ) [Fact modulus.Prime], modulusThreshold < modulus →
      ∀ {error : ℝ} {majorant sparse : ZMod modulus → ℝ},
        IsPseudorandomWithin (rank + 2) (familyRelativeBudget rank)
          error modulus (Fact.out : modulus.Prime).pos majorant →
        error ≤ errorThreshold →
        (∀ value, 0 ≤ sparse value) →
        (∀ value, sparse value ≤ majorant value) →
        density ≤ zmodAverage (Fact.out : modulus.Prime).pos sparse →
        ∃ start step : ZMod modulus, step ≠ 0 ∧
          ∀ index : Fin (rank + 2),
            0 < sparse (start + (index.val : ZMod modulus) * step) := by
  obtain ⟨modulusThreshold, errorThreshold, hErrorThreshold, hCount⟩ :=
    exists_positive_nontrivial_count_parameters
      rank hRank hDensity hDensityUpper
  refine ⟨modulusThreshold, errorThreshold, hErrorThreshold, ?_⟩
  intro modulus _inst hModulus error majorant sparse hPseudorandom hError
    hSparseNonnegative hSparseMajorized hSparseMean
  apply exists_nontrivial_progression_of_positive_count
    (Fact.out : modulus.Prime).pos hSparseNonnegative
  exact hCount modulus hModulus hPseudorandom hError hSparseNonnegative
    hSparseMajorized hSparseMean

end

end Submission.APFamilyRelativeSzemeredi
