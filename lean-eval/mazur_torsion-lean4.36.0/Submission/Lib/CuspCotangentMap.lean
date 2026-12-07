-- Adapted from: here:o037
import Submission.Lib.CuspVelocity
namespace Submission.Lib.CuspCotangentMap
open AlgebraicGeometry CategoryTheory MonObj IsLocalRing PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese
open Submission.Lib.CuspTangent Submission.Lib.CuspVelocity
open scoped PowerSeries TensorProduct
noncomputable section
private abbrev Series := PowerSeries BaseRing
private abbrev D := DualNumber Series
private abbrev disk : Over base :=
  Over.mk (Spec.map (CommRingCat.ofHom ((TrivSqZeroExt.inlHom Series Series).comp C)))
abbrev originEval (J : AbelianScheme base) :
    J.group.X.left.presheaf.stalk (origin J) →+* BaseRing :=
  (Scheme.stalkClosedPointTo η[J.group.X].left).hom
abbrev originStalk (J : AbelianScheme base) := J.group.X.left.presheaf.stalk (origin J)
abbrev originCharacter (p : ℕ) (J : AbelianScheme base) : originStalk J →+* cuspResidueField p :=
  (cuspScalar p).comp (originEval J)
scoped instance originAlgebra (p : ℕ) (J : AbelianScheme base) :
    Algebra (originStalk J) (cuspResidueField p) := (originCharacter p J).toAlgebra
end
end Submission.Lib.CuspCotangentMap
