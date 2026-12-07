import Submission.Lib.HeckeCotangent.FaithfulCotangent
import Submission.Lib.AbelianImageQuotient.HeckeAction
import Submission.Lib.AbelianImageQuotient.Universal
namespace Submission.Lib.HeckeCotangent
open CategoryTheory AlgebraicGeometry MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.AbelianImageQuotient Submission.Lib.GeometricDivisors
open OriginGerm
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} (M : Model p)
private def operator (t : M.T) := (exists_hecke_endomorphism M t).choose
private theorem operator_spec (t : M.T) : M.action t = onPoints (operator M t) :=
  (exists_hecke_endomorphism M t).choose_spec
private theorem operator_ext {t : M.T} (f : M.J.group ⟶ M.J.group)
    (h : M.action t = onPoints f) : operator M t = f := by
  have := M.J.smooth
  have := M.J.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme M.J
  apply Grp.hom_ext
  apply Submission.Lib.GeometricDivisorDescent.hom_ext_on_points
  intro x
  exact DFunLike.congr_fun ((operator_spec M t).symm.trans h) (show geometricGroup M.J from x)
/-- Each integral Hecke operator acts on rational cotangents at the origin. -/
def heckeCotangentRepresentation : M.T →+* Module.End ℚ (V M.J) := by
  let := M.J.commutative
  refine {
    toFun t := diff (operator M t)
    map_one' := ?_
    map_zero' := ?_
    map_add' := ?_
    map_mul' := ?_ }
  · have h : operator M 1 = 𝟙 _ := operator_ext M _ (by
      rw [map_one]
      ext x
      exact (Category.comp_id _).symm)
    rw [h, diff_id]
  · intro a b
    have h : operator M (a*b) = operator M a ≫ operator M b := operator_ext M _ (by
      rw [mul_comm a b, map_mul, operator_spec M b, operator_spec M a]
      ext x
      exact Category.assoc (show Points M.J.group.X from x) _ _)
    rw [h, diff_comp]
  · have h : operator M 0 = 1 := operator_ext M _ (by
      rw [map_zero]
      ext x
      exact (comp_one (M := M.J.group.X) (show Points M.J.group.X from x)).symm)
    rw [h, diff_one]
  · intro a b
    have h : operator M (a+b) = operator M a * operator M b := operator_ext M _ (by
      rw [map_add, operator_spec M a, operator_spec M b]
      ext x
      exact (comp_mul x (operator M a).hom.hom (operator M b).hom.hom).symm)
    rw [h, diff_mul]
theorem heckeCotangentRepresentation_injective : Function.Injective (heckeCotangentRepresentation M) := by
  let := M.J.commutative
  rw [injective_iff_map_eq_zero]
  intro t ht
  have h := eq_one_of_diff_eq_zero (operator M t) ht
  apply M.faithful
  rw [map_zero, operator_spec, h]
  ext x
  exact comp_one (M := M.J.group.X) (show Points M.J.group.X from x)
end
end Submission.Lib.HeckeCotangent
