import Submission.Lib.PrimeChartNormalization
import Submission.Lib.PointedAlbanese
import Submission.Obl.Mazur__smooth_of_generic_optimal_at_five.Differential
import Submission.Obl.Mazur__smooth_of_generic_optimal_at_five.Identity
namespace Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
open CategoryTheory AlgebraicGeometry MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.RelativeTangent
/-- Raynaud exactness is needed only on relative tangent vectors at the
identity of the special fiber. -/
theorem smooth_of_surjective_closed_identity (J A : AbelianScheme base)
    (π : J.group.X ⟶ A.group.X) [IsMonHom π]
    (h : SurjectiveOnRelativeTangent π.left A.group.X.hom
      (η[J.group.X].left (IsLocalRing.closedPoint BaseRing))) :
    Smooth π.left := by
  have := Submission.Lib.PrimeChartNormalization.baseRing_noetherian
  have := J.smooth
  have := A.smooth
  have : Smooth (π.left ≫ A.group.X.hom) := π.w.symm ▸ J.smooth
  have : LocallyOfFiniteType π.left := locallyOfFiniteType_of_comp π.left A.group.X.hom
  have : IsLocallyNoetherian A.group.X.left := LocallyOfFiniteType.isLocallyNoetherian A.group.X.hom
  exact smooth_of_formallySmooth_identity π
    (formallySmooth_stalk_of_surjectiveOnRelativeTangent π.left A.group.X.hom _ h)
end Submission.Obl.Mazur__smooth_of_generic_optimal_at_five
