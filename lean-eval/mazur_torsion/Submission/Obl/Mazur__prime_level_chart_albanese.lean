import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__prime_level_chart_albanese.Compactification
import Submission.Obl.Mazur__prime_level_chart_compactification
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
theorem Submission.Mazur.prime_level_chart_albanese : ∀ (p : ℕ), Nat.Prime p → 13 < p → ∃ (J : Submission.Lib.PointedAlbanese.AbelianScheme Submission.Lib.ModularCuspChart.base) (a : Quiver.Hom (Submission.Lib.ModularCuspChart.chart p) J.group.X), Submission.Lib.PointedAlbanese.IsAlbanese (Submission.Lib.ModularCuspChart.infinity p) J a := by
  intro p hp hp₁₃
  exact Submission.Obl.Mazur__prime_level_chart_albanese.prime_level_chart_albanese_of_compactification p
    (Submission.Mazur.prime_level_chart_compactification p hp hp₁₃)
    Submission.Mazur.pointed_proper_curve_jacobian_at_five
    Submission.Mazur.abelian_scheme_neron_extension_for_curves_at_five
