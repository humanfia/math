import Submission.Lib.AbelSumDetection.JetDetection
namespace Submission.Lib.AbelSumDetection
open AlgebraicGeometry CategoryTheory IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.CuspTangent Submission.Lib.CuspVelocity Submission.Lib.CuspCotangentMap
open scoped TensorProduct DifferentialThickening
noncomputable section
abbrev cuspToBaseResidue (p : ℕ) : cuspResidueField p →+* ResidueField BaseRing :=
  @ResidueField.map _ _ _ _ _ _ (Scheme.stalkClosedPointTo (infinity p).left).hom
    (Scheme.isLocalHom_stalkClosedPointTo' (R := BaseRing) (infinity p).left)
end
end Submission.Lib.AbelSumDetection
