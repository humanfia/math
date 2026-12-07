import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.RationalFunctions
import Submission.Lib.AbelFiberDegree.GenericFinite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.LimitsOver
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
namespace Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct Topology
universe u
set_option backward.isDefEq.respectTransparency false
private theorem cast_eq_stalkSpecializes {Y : Scheme.{u}} {x y : Y} (h : x = y) :
    eqToHom (congrArg Y.presheaf.stalk h.symm) = Y.presheaf.stalkSpecializes (Inseparable.of_eq h).specializes := by
  subst y
  simp
theorem spec_pullFunction {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    [IsDominant f] : Spec.map (pullFunction f) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  rw [pullFunction, cast_eq_stalkSpecializes (map_generic f)]
  exact Submission.Lib.AbelFiberDegree.GenericFinite.spec_fieldMap f
variable {K : Type u} [Field K] {X Y : Over (Spec (.of K))}
@[instance_reducible] noncomputable def functionAlgebra (X : Over (Spec (.of K))) [IsIntegral X.left] :
    Algebra K X.left.functionField :=
  (Spec.preimage (X.left.fromSpecStalk (genericPoint X.left) ≫ X.hom)).hom.toAlgebra
attribute [local instance] functionAlgebra
noncomputable abbrev fieldPoint (X : Over (Spec (.of K))) [IsIntegral X.left] :
    Over (Spec (.of K)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K X.left.functionField)))
noncomputable def fieldInclusion (X : Over (Spec (.of K))) [IsIntegral X.left] : fieldPoint X ⟶ X :=
  Over.homMk (X.left.fromSpecStalk (genericPoint X.left)) (Spec.map_preimage _).symm
noncomputable def algPullFunction [IsIntegral X.left] [IsIntegral Y.left] (f : X ⟶ Y)
    [IsDominant f.left] : Y.left.functionField →ₐ[K] X.left.functionField :=
  { (pullFunction f.left).hom with
    commutes' := fun r => by
      let eX := Spec.preimage (X.left.fromSpecStalk (genericPoint X.left) ≫ X.hom)
      let eY := Spec.preimage (Y.left.fromSpecStalk (genericPoint Y.left) ≫ Y.hom)
      have h : eY ≫ pullFunction f.left = eX := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc,
          spec_pullFunction, Category.assoc, Over.w]
      exact congrArg (fun t : CommRingCat.of K ⟶ _ => t r) h }
noncomputable def fieldPointMap [IsIntegral X.left] [IsIntegral Y.left] (f : X ⟶ Y)
    [IsDominant f.left] : fieldPoint X ⟶ fieldPoint Y :=
  Over.homMk (Spec.map (pullFunction f.left)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (algPullFunction f).comp_algebraMap))
theorem fieldPointMap_inclusion [IsIntegral X.left] [IsIntegral Y.left] (f : X ⟶ Y)
    [IsDominant f.left] : fieldPointMap f ≫ fieldInclusion Y = fieldInclusion X ≫ f :=
  Over.OverMorphism.ext (spec_pullFunction f.left)
section Product
variable (X Y) [IsIntegral X.left] [IsIntegral Y.left] [IsIntegral (X ⊗ Y).left]
  [IsDominant (fst X Y).left] [IsDominant (snd X Y).left]
end Product
end Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
