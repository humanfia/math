import Submission.Lib.EisensteinWeakDescent.IsogenyIndices
import Submission.Lib.EisensteinWeakDescent.ProperDescent
namespace Submission.Lib.EisensteinWeakDescent.ProperIndex
open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open AdicGroup ProperDescent
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
noncomputable section
def extend (G : Over (Spec (.of R))) [GrpObj G] [IsProper G.hom] :
    (Over.mk (fractionInclusion R K) ⟶ G) ≃* (𝟙_ (Over (Spec (.of R))) ⟶ G) :=
  (MulEquiv.ofBijective _ (restrict_bijective R K G)).symm
end
end Submission.Lib.EisensteinWeakDescent.ProperIndex
