import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Obl.Mazur__prime_chart_smooth_at_cusps.CuspSmooth
open AlgebraicGeometry CategoryTheory Submission.Lib.ModularCuspChart
theorem Submission.Mazur.prime_chart_smooth_at_cusps :
    ∀ (p : ℕ), Nat.Prime p → 13 < p → ∀ x : PrimeSpectrum (chartAlgebra p),
      parameter p ∈ x.asIdeal →
      ∃ V : (chart p).left.Opens, x ∈ V ∧ SmoothOfRelativeDimension 1 (V.ι ≫ (chart p).hom) := by
  intro p hp _ x hx
  have : Fact p.Prime := ⟨hp⟩
  exact Obl.Mazur__prime_chart_smooth_at_cusps.exists_smooth_open_at_cusp p x hx
