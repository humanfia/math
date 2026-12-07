import Submission.Tower.Cohomology.ActualIdeleClassPGroupHOne
import Submission.Tower.Cohomology.FieldUnitIdeleDescent

/-!
# Torsion coefficient-map vanishing in unramified p-extensions

The concrete local idèle primitive, principal-idèle exact descent, and actual
idèle-class p-group `H¹` induction combine to kill every finite-order
field-unit two-cocycle in an everywhere-unramified finite p-extension.
-/

namespace Submission.Tower.Cohomology

open RelativeIdeleGroup.Cohomology
open LocalClassFieldTheory

set_option linter.style.haveILetI false

noncomputable section

/-- In an everywhere-unramified finite Galois p-extension, every field-unit
two-cocycle whose values have a common positive exponent is a coboundary. -/
theorem
    fieldUnit_isMulCoboundary₂_of_pow_eq_one_of_everywhereUnramified_pGroup
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime]
    (hP : IsPGroup p (L ≃ₐ[K] L))
    (hunram : Submission.Tower.IsEverywhereUnramified K L)
    (n : ℕ) (hn : 0 < n)
    (c : (L ≃ₐ[K] L) × (L ≃ₐ[K] L) → Lˣ)
    (hc :
      letI := galoisGroupFieldUnitsMulDistribMulAction K L
      groupCohomology.IsMulCocycle₂ c)
    (htors : ∀ gh, c gh ^ n = 1) :
    letI := galoisGroupFieldUnitsMulDistribMulAction K L
    groupCohomology.IsMulCoboundary₂ c := by
  exact fieldUnit_isMulCoboundary₂_of_pow_eq_one_of_everywhereUnramified
    hunram
    (actualRelativeIdeleClass_hOne_isZero_pGroup K L p hP)
    n hn c hc htors

end

end Submission.Tower.Cohomology
