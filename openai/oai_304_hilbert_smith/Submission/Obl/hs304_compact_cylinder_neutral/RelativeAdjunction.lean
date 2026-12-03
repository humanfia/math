import Submission.Obl.hs304_compact_cylinder_neutral.RelativeComparison
import Submission.Obl.hs304_compact_cylinder_neutral.KernelOrthogonal
import Mathlib.CategoryTheory.Adjunction.Triple

set_option autoImplicit false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {D : Type u₃} [Category.{v₃} D]

noncomputable section

/-- The pointwise version suffices when constructing distinguished boundary
data: its objects and arrows need no additional chosen naturality witness. -/
def relativeTraceObjectIso {P : C ⥤ B} [P.CommShift ℤ] [P.IsTriangulated]
    {R : B ⥤ C} (a : P ⊣ R) [IsIso a.counit]
    (J : C) (A : B) (τ : P.obj J ≅ A)
    (hJ : kernelRightOrthogonal P J) : J ≅ R.obj A := by
  let β := a.homEquiv J A τ.hom
  have hβ : P.map β ≫ a.counit.app A = τ.hom :=
    (a.homEquiv_counit (g := a.homEquiv J A τ.hom)).symm.trans
      (Equiv.symm_apply_apply _ _)
  haveI : IsIso (P.map β ≫ a.counit.app A) := by rw [hβ]; infer_instance
  haveI : IsIso (P.map β) := IsIso.of_isIso_comp_right _ (a.counit.app A)
  haveI : IsIso β := isIso_of_map_isIso_on_kernelRightOrthogonal P β hJ
    (rightAdjoint_kernelRightOrthogonal a A)
  exact asIso β

theorem relativeTraceObjectIso_counit {P : C ⥤ B} [P.CommShift ℤ] [P.IsTriangulated]
    {R : B ⥤ C} (a : P ⊣ R) [IsIso a.counit]
    (J : C) (A : B) (τ : P.obj J ≅ A) (hJ : kernelRightOrthogonal P J) :
    P.map (relativeTraceObjectIso a J A τ hJ).hom ≫ a.counit.app A = τ.hom :=
  (a.homEquiv_counit (g := a.homEquiv J A τ.hom)).symm.trans
    (Equiv.symm_apply_apply _ _)

/-- A projected trace identifies a relative object with the genuine right
adjoint as soon as the relative object is orthogonal to the projection kernel. -/
def relativeTraceIso {P : C ⥤ B} [P.CommShift ℤ] [P.IsTriangulated]
    {R : B ⥤ C} (a : P ⊣ R) [IsIso a.counit]
    (F : D ⥤ C) (U : D ⥤ B) (τ : F ⋙ P ≅ U)
    (hF : ∀ A : D, kernelRightOrthogonal P (F.obj A)) : F ≅ U ⋙ R := by
  let β := relativeTraceComparison a F U τ.hom
  have hβ (A : D) : IsIso (β.app A) := by
    haveI : IsIso (P.map (β.app A) ≫ a.counit.app (U.obj A)) := by
      change IsIso (P.map ((relativeTraceComparison a F U τ.hom).app A) ≫ _)
      rw [relativeTraceComparison_counit]
      infer_instance
    haveI : IsIso (P.map (β.app A)) :=
      IsIso.of_isIso_comp_right _ (a.counit.app (U.obj A))
    exact isIso_of_map_isIso_on_kernelRightOrthogonal P (β.app A) (hF A)
      (rightAdjoint_kernelRightOrthogonal a (U.obj A))
  haveI : IsIso β := (NatTrans.isIso_iff_isIso_app β).mpr hβ
  exact asIso β

theorem relativeTraceIso_counit {P : C ⥤ B} [P.CommShift ℤ] [P.IsTriangulated]
    {R : B ⥤ C} (a : P ⊣ R) [IsIso a.counit]
    (F : D ⥤ C) (U : D ⥤ B) (τ : F ⋙ P ≅ U)
    (hF : ∀ A : D, kernelRightOrthogonal P (F.obj A)) (A : D) :
    P.map ((relativeTraceIso a F U τ hF).hom.app A) ≫ a.counit.app (U.obj A) =
      τ.hom.app A :=
  relativeTraceComparison_counit a F U τ.hom A

/-- The interval adjoint triple supplies the required invertible right
counit from the actual invertible inverse-image unit. -/
def relativeTraceIsoOfUnit {H : B ⥤ C} {P : C ⥤ B}
    [P.CommShift ℤ] [P.IsTriangulated] {R : B ⥤ C}
    (a : H ⊣ P) (b : P ⊣ R) (hu : ∀ A : B, IsIso (a.unit.app A))
    (F : D ⥤ C) (U : D ⥤ B) (τ : F ⋙ P ≅ U)
    (hF : ∀ A : D, kernelRightOrthogonal P (F.obj A)) : F ≅ U ⋙ R := by
  haveI : IsIso a.unit := (NatTrans.isIso_iff_isIso_app a.unit).mpr hu
  haveI : IsIso b.counit :=
    (Adjunction.Triple.isIso_unit_iff_isIso_counit
      (⟨a, b⟩ : Adjunction.Triple H P R)).mp inferInstance
  exact relativeTraceIso b F U τ hF

theorem relativeTraceIsoOfUnit_counit {H : B ⥤ C} {P : C ⥤ B}
    [P.CommShift ℤ] [P.IsTriangulated] {R : B ⥤ C}
    (a : H ⊣ P) (b : P ⊣ R) (hu : ∀ A : B, IsIso (a.unit.app A))
    (F : D ⥤ C) (U : D ⥤ B) (τ : F ⋙ P ≅ U)
    (hF : ∀ A : D, kernelRightOrthogonal P (F.obj A)) (A : D) :
    P.map ((relativeTraceIsoOfUnit a b hu F U τ hF).hom.app A) ≫
        b.counit.app (U.obj A) = τ.hom.app A :=
  relativeTraceComparison_counit b F U τ.hom A

end
end Submission.Obl.hs304_compact_cylinder_neutral
