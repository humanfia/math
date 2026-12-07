import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.GenericProducts
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.NormalSchemes
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Group
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
universe u
variable {k : Type u} [Field k] {X Y Z : Over (Spec (.of k))}
set_option backward.isDefEq.respectTransparency false
attribute [local instance] functionAlgebra
private theorem isIso_fieldStalk (y : Spec (.of k)) :
    IsIso (Spec.preimage ((Spec (.of k)).fromSpecStalk y)) := by
  rw [Subsingleton.elim y (IsLocalRing.closedPoint k), ← Spec_stalkClosedPointIso, Spec.preimage_map]
  infer_instance
theorem function_essFiniteType (X : Over (Spec (.of k))) [IsIntegral X.left] [LocallyOfFiniteType X.hom] :
    Algebra.EssFiniteType k X.left.functionField := by
  let x := genericPoint X.left
  let t := Spec.preimage ((Spec (.of k)).fromSpecStalk (X.hom x))
  have : IsIso t := isIso_fieldStalk _
  have e : t ≫ X.hom.stalkMap x = Spec.preimage (X.left.fromSpecStalk x ≫ X.hom) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  apply RingHom.essFiniteType_algebraMap.mp
  change (Spec.preimage _).hom.EssFiniteType
  rw [← e]
  exact (RingHom.EssFiniteType.respectsIso.cancel_left_isIso _ _).mpr (LocallyOfFiniteType.stalkMap _ _)
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
