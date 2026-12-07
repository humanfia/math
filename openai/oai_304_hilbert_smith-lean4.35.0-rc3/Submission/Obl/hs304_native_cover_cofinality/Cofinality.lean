-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/Cofinality.lean.
-- Earlier source attribution is preserved below.
import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
import Submission.Obl.hs304_native_cover_cofinality.Density

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_cover_cofinality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
open scoped ZeroObject

noncomputable section

variable {C D₁ D₂ : Type*} [Category* C] [Category* D₁] [Category* D₂]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]

/-- The geometric support factorization and generation statements imply
cofinality for any models of the two actual Verdier quotients. The target
categories need no specified triangulated structures for this conclusion. -/
theorem localization_cofinal_of_support_generation
    (A B : ObjectProperty C)
    [A.IsTriangulated] [B.IsTriangulated] [B.IsClosedUnderIsomorphisms]
    [A.IsVerdierLeftLocalizing B]
    (hgen : (A ⊔ B).triangEnvelope = ⊤)
    (L₁ : A.FullSubcategory ⥤ D₁) (L₂ : C ⥤ D₂)
    [L₁.IsLocalization (B.inverseImage A.ι).trW] [L₂.IsLocalization B.trW]
    (F : D₁ ⥤ D₂) (e : L₁ ⋙ F ≅ A.ι ⋙ L₂) :
    F.Full ∧ F.Faithful ∧
      ∀ Y : D₂, ∃ X : D₁, Nonempty (Retract Y (F.obj X)) := by
  let ff := IsVerdierLeftLocalizing.fullyFaithful A B e
  refine ⟨ff.full, ff.faithful, ?_⟩
  let W₁ := (B.inverseImage A.ι).trW
  let W₂ := B.trW
  let H := (A.triangulatedLocalizerMorphism B).localizedFunctor W₁.Q W₂.Q
  let c : A.ι ⋙ W₂.Q ≅ W₁.Q ⋙ H :=
    CatCommSq.iso (A.triangulatedLocalizerMorphism B).functor W₁.Q W₂.Q H
  let : W₁.Q.mapArrow.EssSurj := Localization.essSurj_mapArrow W₁.Q W₁
  let : H.IsTriangulated := Functor.isTriangulated_of_precomp_iso c.symm
  let : W₂.Q.EssSurj := Localization.essSurj W₂.Q W₂
  have hdense : ∀ Y : W₂.Localization,
      ∃ X : W₁.Localization, Nonempty (Retract Y (H.obj X)) := by
    apply retract_dense_of_localized_generation W₂.Q H A B hgen
    · intro X hX
      exact ⟨W₁.Q.obj ⟨X, hX⟩, ⟨(c.app ⟨X, hX⟩).symm⟩⟩
    · intro X hX
      have hs : W₂ (0 : X ⟶ 0) :=
        ObjectProperty.trW.mk' B (contractible_distinguished X) hX
      exact (W₂.Q.map_isZero (isZero_zero C)).of_iso
        (Localization.isoOfHom W₂.Q W₂ (0 : X ⟶ 0) hs)
  let E := Localization.equivalenceFromModel L₂ W₂
  let q : W₂.Q ⋙ E.functor ≅ L₂ :=
    Localization.qCompEquivalenceFromModelFunctorIso L₂ W₂
  let : W₁.Q.EssSurj := Localization.essSurj W₁.Q W₁
  intro Y
  obtain ⟨X, ⟨r⟩⟩ := hdense (E.inverse.obj Y)
  let X₀ := W₁.Q.objPreimage X
  let t : E.functor.obj (H.obj X) ≅ F.obj (L₁.obj X₀) :=
    E.functor.mapIso (H.mapIso (W₁.Q.objObjPreimageIso X).symm) ≪≫
      E.functor.mapIso (c.app X₀).symm ≪≫
        q.app X₀.obj ≪≫ (e.app X₀).symm
  exact ⟨L₁.obj X₀, ⟨(Retract.ofIso (E.counitIso.app Y).symm).trans
    ((r.map E.functor).trans (Retract.ofIso t))⟩⟩

end
end Submission.Obl.hs304_native_cover_cofinality
