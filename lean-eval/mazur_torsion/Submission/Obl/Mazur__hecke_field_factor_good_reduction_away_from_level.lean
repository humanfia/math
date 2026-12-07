import Mathlib
import ChallengeDeps
import Submission.Lib.GeometricDivisors
import Submission.Lib.PointedAlbanese
import Submission.Lib.PrimaryHeckeDescent
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.CuspSmooth
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.FiniteChart
set_option linter.unusedVariables false
open Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level in
theorem Submission.Mazur.hecke_field_factor_good_reduction_away_from_level : ∀ (p : ℕ), Nat.Prime p → ∀ (M : Submission.Lib.PrimeEisensteinQuotient.Model p) (D : Submission.Lib.PrimaryHeckeDescent.FieldFactor M), ∀ (r : ℕ) [Fact (Nat.Prime r)], r ≠ p → ∃ J : Submission.Lib.PointedAlbanese.AbelianScheme (AlgebraicGeometry.Spec (CommRingCat.of (Rat.padicValuation r).valuationSubring)), Nonempty (CategoryTheory.Iso (Submission.Lib.GeometricDivisors.baseChange (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (Rat.padicValuation r).valuationSubring.subtype)) J).group D.A.group) := by
  intro p hp M D r _ hrp
  let : Fact p.Prime := ⟨hp⟩
  exact good_of_cusps p M D r hrp (fun P _ ht ↦ smooth_integer_cusps p P ht)
