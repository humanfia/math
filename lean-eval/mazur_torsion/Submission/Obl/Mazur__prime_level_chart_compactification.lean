import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Obl.Mazur__normalized_finite_j_open_smooth
import Submission.Obl.Mazur__prime_chart_smooth_at_cusps
import Submission.Obl.Mazur__connected_closed_fiber_of_finite_projective_line_cover
import Submission.Obl.Mazur__prime_level_chart_compactification.ProjectiveCharts
import Submission.Obl.Mazur__prime_level_chart_compactification.GlobalFunctions
import Submission.Obl.Mazur__prime_level_chart_compactification.Fibers
open AlgebraicGeometry CategoryTheory
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCompactification.ChartModel
open Submission.Lib.PrimeChartCompactification.ProjectiveLine Submission.Lib.PrimeChartFiniteJ
open Submission.Obl.Mazur__prime_level_chart_compactification
theorem Submission.Mazur.prime_level_chart_compactification : ∀ (p : ℕ), Nat.Prime p → 13 < p → ∃ (C : CategoryTheory.Over Submission.Lib.ModularCuspChart.base) (i : Quiver.Hom (Submission.Lib.ModularCuspChart.chart p) C), AlgebraicGeometry.IsOpenImmersion i.left ∧ AlgebraicGeometry.SmoothOfRelativeDimension 1 C.hom ∧ AlgebraicGeometry.IsProper C.hom ∧ AlgebraicGeometry.GeometricallyIntegral C.hom := by
  intro p hp hp₁₃
  let : Fact p.Prime := ⟨hp⟩
  have hs := smooth_of_finiteJ_of_cusps p
    (Submission.Mazur.normalized_finite_j_open_smooth p hp₁₃)
    (Submission.Mazur.prime_chart_smooth_at_cusps p hp hp₁₃)
  have := SmoothOfRelativeDimension.smooth 1 (curve p).hom
  have := separated_curve p
  have := universallyClosed_curve p
  have hproper : IsProper (curve p).hom := {}
  have := integral_curve p
  let c := infinity p ≫ inclusion p
  have hΓ := isIso_appTop_of_section (curve p) c
  let u : curve p ⟶ Over.mk (structureMap BaseRing) := Over.homMk (projection p) rfl
  have hc := Submission.Mazur.connected_closed_fiber_of_finite_projective_line_cover
    (curve p) u (finite_projection p) hΓ c
  exact compactification_of_connected_specialFiber p hs hc
