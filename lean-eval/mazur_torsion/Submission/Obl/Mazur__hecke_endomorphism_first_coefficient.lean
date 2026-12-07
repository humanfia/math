import Mathlib
import ChallengeDeps
import Submission.Lib.CuspVelocity
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.PrimeTrace
import Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.EndomorphismRecursion
set_option linter.unusedVariables false
theorem Submission.Mazur.hecke_endomorphism_first_coefficient : ∀ (p : ℕ), Nat.Prime p → 13 < p → ∀ (J : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (a : Quiver.Hom (Submission.Lib.ModularCuspChart.chart p) J.group.X), Submission.Lib.PointedAlbanese.IsAlbanese (Submission.Lib.ModularCuspChart.infinity p) J a → ∀ (n : ℕ), 0 < n → ∃ t : Quiver.Hom J.group.X J.group.X, CategoryTheory.IsMonHom t ∧ ∀ u : J.group.X.left.presheaf.stalk (Submission.Lib.CuspVelocity.origin J), PowerSeries.coeff 1 (Submission.Lib.CuspVelocity.invariantExpansion (CategoryTheory.CategoryStruct.comp a t) u) = PowerSeries.coeff n (Submission.Lib.CuspVelocity.invariantExpansion a u) := by
  intro p hp _ J a ha
  exact Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.endomorphisms_of_prime_traces hp a ha
    (Submission.Obl.Mazur__hecke_endomorphism_first_coefficient.integral_prime_trace p hp a)
