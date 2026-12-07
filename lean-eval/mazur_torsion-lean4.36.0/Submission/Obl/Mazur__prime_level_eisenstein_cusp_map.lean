import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PrimeChartNormalization
import Submission.Obl.Mazur__prime_level_chart_albanese
import Submission.Obl.Mazur__prime_level_rank_zero_optimal_quotient
import Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
import Submission.Obl.Mazur__hecke_translate_unramified_stalk
import Submission.Obl.Mazur__prime_level_eisenstein_cusp_map.GenericFiber
import Submission.Obl.Mazur__prime_level_eisenstein_cusp_map.Unramified
set_option linter.unusedVariables false
open AlgebraicGeometry CategoryTheory Submission.Lib.ModularCuspChart
open Submission.Obl.Mazur__prime_level_eisenstein_cusp_map
theorem Submission.Mazur.prime_level_eisenstein_cusp_map : ∀ (p : ℕ), Nat.Prime p → 13 < p → ∃ (A : CategoryTheory.Over Submission.Lib.ModularCuspChart.base) (_ : CategoryTheory.GrpObj A) (f : Quiver.Hom (Submission.Lib.ModularCuspChart.chart p) A), AlgebraicGeometry.Smooth A.hom ∧ Finite (Submission.Lib.ModularCuspChart.Section A) ∧ Submission.Lib.ModularCuspChart.UnramifiedAtInfinity f := by
  intro p hp hp13
  obtain ⟨J, a, ha⟩ := prime_level_chart_albanese p hp hp13
  obtain ⟨A, π, d, hπ, hdim, hgeneric, hfinite⟩ :=
    prime_level_rank_zero_optimal_quotient p hp hp13 J a ha
  have hsmooth := smooth_of_generic_optimal_at_five J A π hπ hgeneric
  obtain ⟨t, _, hstalk⟩ :=
    hecke_translate_unramified_stalk p hp hp13 J a ha A π d hπ hdim hsmooth
  let f : chart p ⟶ A.group.X := a ≫ t ≫ π
  have : Fact p.Prime := ⟨hp⟩
  have : LocallyOfFiniteType (f.left ≫ A.group.X.hom) :=
    f.w.symm ▸ Lib.PrimeChartNormalization.chart_locallyOfFiniteType p
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp _ A.group.X.hom
  have : IsProper A.group.X.hom := A.proper
  have : Finite (rationalBase ⟶ A.group.X) := hfinite
  exact ⟨A.group.X, A.group.grp, f, A.smooth,
    finite_sections_of_finite_rationalPoints A.group.X, unramifiedAtInfinity_of_stalk f hstalk⟩
