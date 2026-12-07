import Submission.ClassNumberInterface
import Submission.RootDiscriminant

/-!
# Exact remaining tower interface

After the checked class-number estimate, it is enough to construct admissible
quadratic fields with fixed split primes and denominator, uniformly bounded
root discriminant, and unbounded degree.
-/

namespace Submission.TowerInterface

open Submission.IdealClass

theorem erdos_unit_distance_of_admissible_rootDiscr_data
    (t D : ℕ) (hD : 0 < D) (R : ℝ)
    (hγ : 0 < (t : ℝ) * Real.log 2 -
      Real.log ((max 2 R) ^ (8 : ℝ)))
    (hdata : ∀ N : ℕ,
      ∃ (d : ℕ) (A : AdmissibleDatum),
        A.t = t ∧ A.denom = D ∧ A.f = d + 1 ∧
        (N : ℝ) ≤ Real.exp
          (((t : ℝ) * Real.log 2 -
            Real.log ((max 2 R) ^ (8 : ℝ))) * (d + 1) / 2) ∧
        2 ≤ Real.exp
          (((t : ℝ) * Real.log 2 -
            Real.log ((max 2 R) ^ (8 : ℝ))) * (d + 1) / 4) ∧
        NumberField.rootDiscr A.K ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  have hH : 0 < (max 2 R) ^ (8 : ℝ) := by positivity
  apply Submission.ArithmeticInterface.erdos_unit_distance_of_admissible_data
    t D hD ((max 2 R) ^ (8 : ℝ)) hH hγ
  intro N
  obtain ⟨d, A, ht, hdenom, hf, hN, habsorb, hroot⟩ := hdata N
  refine ⟨d, A, ht, hdenom, hf, hN, habsorb, ?_⟩
  exact Submission.ClassNumberInterface.classNumber_le_uniform_base A R hroot

/-- Version matching the unramified-tower construction: it is enough to bound
the root discriminants of the totally real fields `A.L`; adjoining `i` costs
at most the fixed factor two. -/
theorem erdos_unit_distance_of_admissible_real_rootDiscr_data
    (t D : ℕ) (hD : 0 < D) (R : ℝ)
    (hγ : 0 < (t : ℝ) * Real.log 2 -
      Real.log ((max 2 (2 * R)) ^ (8 : ℝ)))
    (hdata : ∀ N : ℕ,
      ∃ (d : ℕ) (A : AdmissibleDatum),
        A.t = t ∧ A.denom = D ∧ A.f = d + 1 ∧
        (N : ℝ) ≤ Real.exp
          (((t : ℝ) * Real.log 2 -
            Real.log ((max 2 (2 * R)) ^ (8 : ℝ))) * (d + 1) / 2) ∧
        2 ≤ Real.exp
          (((t : ℝ) * Real.log 2 -
            Real.log ((max 2 (2 * R)) ^ (8 : ℝ))) * (d + 1) / 4) ∧
        NumberField.rootDiscr A.L ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  apply erdos_unit_distance_of_admissible_rootDiscr_data
    t D hD (2 * R) hγ
  intro N
  obtain ⟨d, A, ht, hdenom, hf, hN, habsorb, hroot⟩ := hdata N
  refine ⟨d, A, ht, hdenom, hf, hN, habsorb, ?_⟩
  exact (Submission.RootDiscriminant.rootDiscr_adjoin_i_bound A).trans
    (mul_le_mul_of_nonneg_left hroot (by norm_num))

end Submission.TowerInterface
