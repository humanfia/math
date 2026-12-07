import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GeneratedTarget
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.MappingModel
import Submission.Lib.AbelDegreeSpecialization.TupleGeometry
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.IntegralAlbaneseSum
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors Submission.Lib.AbelSum
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.AbelDegreeSpecialization
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open BoundedRelations Submission.Lib.GeometricDivisorDescent
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- A surjective Abel sum on a dense generic fiber covers the entire model. -/
theorem model_sum_of_generic_sum {S T : Scheme} (i : T ⟶ S)
    [IsSchemeTheoreticallyDominant i] [QuasiCompact i] {C : Over S} [IsProper C.hom]
    {J : AbelianScheme S} (a : C ⟶ J.group.X) (n : ℕ)
    (h : Surjective (sumMap (baseChange i J) ((Over.pullback i).map a) n).left) :
    Surjective (sumMap J a n).left := by
  have : IsProper (tuple C n).hom := tuple_property C (@IsProper) inferInstance n
  have := J.proper
  have := J.smooth
  apply Mazur__abelian_quotient_good_reduction_at_five.surjective_of_surjective_generic_map i
  rw [sum_baseChange, Over.comp_left]
  let e := asIso (piComparison (Over.pullback i) (fun _ : Fin n ↦ C))
  exact inferInstanceAs (Surjective (e.hom.left ≫ (sumMap (baseChange i J) ((Over.pullback i).map a) n).left))
/-- Base change preserves the surjectivity of a fixed generating sum. -/
theorem fiber_sum {S T : Scheme} (i : T ⟶ S) {C : Over S} {J : AbelianScheme S}
    (a : C ⟶ J.group.X) (n : ℕ) (h : Surjective (sumMap J a n).left) :
    Surjective (sumMap (baseChange i J) ((Over.pullback i).map a) n).left := by
  let F := Over.pullback i
  let e := asIso (piComparison F (fun _ : Fin n ↦ C))
  let g := sumMap (baseChange i J) (F.map a) n
  have : Surjective (F.map (sumMap J a n)).left :=
    MorphismProperty.of_isPullback (P := @Surjective) (Lib.GroupHomExtension.base_change_square i _).flip h
  have eqn : e.inv ≫ F.map (sumMap J a n) = g := by
    rw [sum_baseChange]
    exact e.inv_hom_id_assoc g
  change Surjective g.left
  rw [← eqn, Over.comp_left]
  infer_instance
variable {C : Over base} [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
  [GeometricallyIntegral C.hom] {c : Section C} {J : AbelianScheme base}
  {a : C ⟶ J.group.X}
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.IntegralAlbaneseSum
