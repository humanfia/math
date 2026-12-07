-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/CofinalityTransport.lean; only the namespace is renamed.
import Submission.Lib.HS304PoleRowInputs
import Mathlib.CategoryTheory.Localization.Equivalence
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Triangulated.Adjunction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304PoleRowInputs

noncomputable section

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [HasZeroObject C] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  [IsTriangulated C] [IsTriangulated D]

/-- An exact equivalence may be precomposed with any model of the quotient
by a support property, giving the corresponding native quotient model. -/
theorem isLocalization_precomp_equivalence (P : ObjectProperty D)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    {B : Type*} [Category* B] (R : D ⥤ B) [R.IsLocalization P.trW] :
    (e.functor ⋙ R).IsLocalization (P.inverseImage e.functor).trW := by
  letI := e.commShiftInverse ℤ
  letI := e.commShift_of_functor ℤ
  letI : e.IsTriangulated := Equivalence.IsTriangulated.mk' e inferInstance
  refine Functor.IsLocalization.of_equivalence_source R P.trW (e.functor ⋙ R)
    (P.inverseImage e.functor).trW e.symm ?_ ?_ ?_
  · intro X Y f hf
    apply MorphismProperty.le_isoClosure
    apply (P.inverseImage_trW_iff e.functor _).mpr
    exact (P.trW.arrow_mk_iso_iff (Arrow.isoOfNatIso e.counitIso (Arrow.mk f))).mpr hf
  · exact P.inverseImage_trW_isInverted e.functor R
  · exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso R ≪≫ R.leftUnitor

/-- The intrinsic cover cofinality assertion is unchanged by an exact
change of the ambient native category. The localization models themselves
are arbitrary, as required by the frozen cofinality input. -/
theorem coverCofinal_of_inverseImage (P Q : ObjectProperty D)
    [P.IsTriangulated] [Q.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms]
    (e : C ≌ D) [e.functor.CommShift ℤ] [e.functor.IsTriangulated]
    (h : CoverCofinal C (P.inverseImage e.functor) (Q.inverseImage e.functor)) :
    CoverCofinal D P Q := by
  intro A B _ _ L R F hL hR hfac
  letI := hL
  letI := hR
  obtain ⟨fac⟩ := hfac
  let eQ := e.congrFullSubcategory (P := Q.inverseImage e.functor) (Q := Q) rfl
  letI : eQ.functor.CommShift ℤ :=
    ObjectProperty.commShiftLift Q ((Q.inverseImage e.functor).ι ⋙ e.functor) _
  letI : eQ.functor.IsTriangulated :=
    ObjectProperty.isTriangulated_lift Q ((Q.inverseImage e.functor).ι ⋙ e.functor) _
  have hLC : (eQ.functor ⋙ L).IsLocalization
      ((P.inverseImage e.functor).inverseImage (Q.inverseImage e.functor).ι).trW := by
    exact isLocalization_precomp_equivalence (P.inverseImage Q.ι) eQ L
  have hRC : (e.functor ⋙ R).IsLocalization (P.inverseImage e.functor).trW :=
    isLocalization_precomp_equivalence P e R
  let cQ : eQ.functor ⋙ Q.ι ≅ (Q.inverseImage e.functor).ι ⋙ e.functor := Iso.refl _
  let facC : (eQ.functor ⋙ L) ⋙ F ≅ (Q.inverseImage e.functor).ι ⋙ (e.functor ⋙ R) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft eQ.functor fac ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cQ R ≪≫
      Functor.associator _ _ _
  exact h A B (eQ.functor ⋙ L) (e.functor ⋙ R) F hLC hRC ⟨facC⟩

end
end Submission.Obl.hs304_hemisphere_two_region_base
