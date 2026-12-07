import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.RationalAlbanese
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PointedHeckeTrace
import Submission.Obl.Mazur__prime_level_chart_compactification
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.PrimeEisensteinQuotient
/-- A smooth proper rational compactification of the chart supplies its pointed Albanese
and the prime Hecke correspondences on that Albanese. -/
theorem heckeModel_of_rational_compactification (p : ℕ) (hp : p.Prime) (C : Over baseQ)
    [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    (i : chartQ p ⟶ C) [IsOpenImmersion i.left] : Nonempty (Model p) := by
  obtain ⟨J, a, ha⟩ := RationalAlbanese.exists_open_curve_albanese i (infinityQ p)
  exact nonempty_heckeModel_of_chartAlbanese hp J a ha
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
