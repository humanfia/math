-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/BranchDegree/LineGenerator.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree.PointGenerator
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.LevelCrossings.CuspMultidegree
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.NodalPicard.IntegralBranch
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open LevelCrossings IntegralCusps
noncomputable section
variable (k : Type) [Field k] [IsAlgClosed k]
theorem infinity_generates (L : Picard.Group (projectiveLine k).left) :
    ∃ n : ℤ, L = infinityClass k ^ n := by
  have : IsIntegral (projectiveLine k).left := Submission.Lib.RationalCurveConstancy.projectiveLine_integral k
  have : SmoothOfRelativeDimension 1 (projectiveLine k).hom := SemistablePicard.projective_line_smooth k
  have := SmoothOfRelativeDimension.smooth 1 (projectiveLine k).hom
  have := LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  have : IsProper (projectiveLine k).hom := proper_structureMap k
  have := QuasiCompact.compactSpace_of_compactSpace (projectiveLine k).hom
  have : IsOpenImmersion (lineInclusion k).left := openImmersion_affineChart k
  have : AlgebraicGeometry.IsNoetherian (projectiveLine k).left := {}
  exact power_of_point_complement (X := (projectiveLine k).left) (dvr_curve_point (projectiveLine k).hom) (lineInclusion k).left
    (infinityDivisor k) (fun _ hz ↦ eq_lineInfinity k hz) L (NodalPicard.polynomial_picard_trivial _)
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.BranchDegree
