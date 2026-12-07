/-
The elementary specialization below is adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ProPGroups/GolodShafarevichTower.lean`.

This file does not assume or postulate Shafarevich's relation-rank theorem.  It
checks the algebraic fact needed to specialize that theorem once its
unconditional proof has been supplied.
-/

import Submission.Tower.ProPGroups
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

namespace Submission.Tower

open NumberField

/-- A cubic number field cannot contain a primitive cube root of unity. -/
theorem no_primitive_cubeRoot_of_cubic
    (F : Type) [Field F] [CharZero F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    ¬ ∃ ζ : F, IsPrimitiveRoot ζ 3 := by
  rintro ⟨ζ, hζ⟩
  have hint : IsIntegral ℚ ζ := Algebra.IsIntegral.isIntegral ζ
  have hirr : Irreducible (Polynomial.cyclotomic 3 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by decide)
  have hcyc : minpoly ℚ ζ = Polynomial.cyclotomic 3 ℚ :=
    (hζ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  have hdeg : (minpoly ℚ ζ).natDegree = 2 := by
    rw [hcyc, Polynomial.natDegree_cyclotomic]
    decide
  have hdvd : (minpoly ℚ ζ).natDegree ∣ Module.finrank ℚ F :=
    minpoly.degree_dvd hint
  rw [hdeg, hcubic] at hdvd
  exact absurd hdvd (by decide)

/-- The signature contribution in Shafarevich's bound is exactly two for a
totally real cubic field. -/
theorem cubic_totallyReal_signature_term
    (F : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    NumberField.InfinitePlace.nrRealPlaces F +
        NumberField.InfinitePlace.nrComplexPlaces F - 1 = 2 := by
  have hreal : NumberField.InfinitePlace.nrRealPlaces F = 3 := by
    have h := IsTotallyReal.finrank (K := F)
    omega
  have hcomplex : NumberField.InfinitePlace.nrComplexPlaces F = 0 :=
    IsTotallyReal.nrComplexPlaces_eq_zero F
  omega

end Submission.Tower
