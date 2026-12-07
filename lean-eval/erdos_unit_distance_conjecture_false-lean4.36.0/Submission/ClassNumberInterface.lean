import Submission.ArithmeticInterface
import Submission.ClassNumberBound

/-!
# Uniform class-number base for admissible quadratic fields

The explicit Minkowski bound becomes an ordinary natural power `H ^ f` once
the root discriminant is uniformly bounded and `[K : ℚ] = 2f`.
-/

namespace Submission.ClassNumberInterface

set_option linter.style.haveILetI false

open Submission.IdealClass

theorem admissible_finrank_K (A : AdmissibleDatum) :
    Module.finrank ℚ A.K = 2 * A.f := by
  calc
    Module.finrank ℚ A.K =
        Module.finrank ℚ A.L * Module.finrank A.L A.K := by
      symm
      exact Module.finrank_mul_finrank ℚ A.L A.K
    _ = A.f * 2 := by
      rw [AdmissibleDatum.f,
        Algebra.IsQuadraticExtension.finrank_eq_two A.L A.K]
    _ = 2 * A.f := by omega

/-- A root-discriminant bound `rootDiscr K ≤ R` gives the uniform ordinary
power bound required by the ideal-class construction, with
`H = max 2 R ^ 8`. -/
theorem classNumber_le_uniform_base
    (A : AdmissibleDatum) (R : ℝ)
    (hroot : NumberField.rootDiscr A.K ≤ R) :
    (NumberField.classNumber A.K : ℝ) ≤
      ((max 2 R) ^ (8 : ℝ)) ^ A.f := by
  letI : Algebra ℚ A.K := DivisionRing.toRatAlgebra
  letI : IsEmpty
      {w : NumberField.InfinitePlace A.K // w.IsReal} := A.noRealPlaces
  have hfinrank : Module.finrank ℚ A.K = 2 * A.f := by
    have hsig :=
      NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := A.K)
    simpa [NumberField.InfinitePlace.nrRealPlaces,
      NumberField.InfinitePlace.nrComplexPlaces, A.card_complexPlaces] using hsig.symm
  have hmink :=
    Submission.ClassNumberBound.minkowski_class_number_bound_explicit A.K
  have hbase : max 2 (NumberField.rootDiscr A.K) ≤ max 2 R :=
    max_le_max_left _ hroot
  have hbase_nonneg : 0 ≤ max 2 (NumberField.rootDiscr A.K) := by
    exact le_trans (by norm_num) (le_max_left _ _)
  have hexp_nonneg : 0 ≤ (4 : ℝ) * Module.finrank ℚ A.K := by positivity
  refine hmink.trans ?_
  calc
    max 2 (NumberField.rootDiscr A.K) ^
          ((4 : ℝ) * Module.finrank ℚ A.K)
        ≤ max 2 R ^ ((4 : ℝ) * Module.finrank ℚ A.K) :=
      Real.rpow_le_rpow hbase_nonneg hbase hexp_nonneg
    _ = max 2 R ^ ((8 : ℝ) * A.f) := by
      rw [hfinrank]
      congr 1
      push_cast
      ring
    _ = (max 2 R ^ (8 : ℝ)) ^ (A.f : ℝ) := by
      exact Real.rpow_mul (by positivity : 0 ≤ max 2 R) 8 A.f
    _ = ((max 2 R) ^ (8 : ℝ)) ^ A.f := by
      rw [Real.rpow_natCast]

end Submission.ClassNumberInterface
