-- Adapted from this LOT tree, obligation o237, session x0850,
-- commit be8f73a5c5bfd73435b5b07da65fce22f4a45079, file Submission/Obl/hs304_localization_neutral_form_lift/NeutralCompletion.lean.
-- Original provenance comments are retained below.
-- Adapted from this LOT tree, o185, session x0669, commit 2cb23d3.
-- Source: Submission/Obl/hs304_open_support_witt_exactness/NeutralCompletion.lean.
-- This helper was unaccepted when adapted; imports are accepted libraries and local helpers.
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.SquareZeroIsometry
import Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift.SymmetricRoofs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  (D : Duality C)

/-- Transport a nonsingular form along a specified object isomorphism. -/
noncomputable def transportForm (A : D.Form) {X : C} (e : X ≅ A.obj) : D.Form where
  obj := X
  pairing := e ≪≫ A.pairing ≪≫ D.functor.mapIso e.op
  symmetric := symmetric_pullback D A.pairing.hom A.symmetric e.hom

noncomputable def transportFormIsometry (A : D.Form) {X : C} (e : X ≅ A.obj) :
    (transportForm D A e).Isometry A where
  iso := e
  preserves := rfl

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] [Linear ℚ C]

/-- Two nonsingular completions of the same lagrangian connecting map are
isometric, even when their middle objects and inclusions differ. -/
theorem lagrangian_completions_isometric (A B : D.Form) (L : A.Lagrangian)
    (i : L.obj ⟶ B.obj)
    (hB : B.lagrangianTriangle L.obj i L.connecting ∈ distTriang C) :
    Nonempty (A.Isometry B) := by
  let TA := A.lagrangianTriangle L.obj L.inclusion L.connecting
  let TB := B.lagrangianTriangle L.obj i L.connecting
  let eT : TA ≅ TB := isoTriangleOfIso₁₃ TA TB L.distinguished hB
    (Iso.refl _) (Iso.refl _) (by
      change L.connecting ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 L.obj) =
        𝟙 (D.obj L.obj) ≫ L.connecting
      rw [(shiftFunctor C (1 : ℤ)).map_id, Category.comp_id, Category.id_comp])
  let e : A.obj ≅ B.obj := Triangle.π₂.mapIso eT
  have hi : L.inclusion ≫ e.hom = i := by
    have h := eT.hom.comm₁
    change L.inclusion ≫ e.hom = 𝟙 L.obj ≫ i at h
    exact h.trans (Category.id_comp i)
  have hv : e.hom ≫ B.pairing.hom ≫ D.map i = A.pairing.hom ≫ D.map L.inclusion := by
    have h := eT.hom.comm₂
    change (A.pairing.hom ≫ D.map L.inclusion) ≫ 𝟙 (D.obj L.obj) =
      e.hom ≫ (B.pairing.hom ≫ D.map i) at h
    exact h.symm.trans (Category.comp_id _)
  let P := transportForm D B e
  have hP : P.pairing.hom ≫ D.map L.inclusion = A.pairing.hom ≫ D.map L.inclusion := by
    change (e.hom ≫ B.pairing.hom ≫ D.map e.hom) ≫ D.map L.inclusion = _
    rw [Category.assoc, Category.assoc, ← D.map_comp, hi]
    exact hv
  obtain ⟨f⟩ := lagrangian_completion_isometric A L P.pairing P.symmetric hP
  let f' := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _
    (categoricalIsometry D f)
  exact ⟨sheafIsometry D
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _ f'
      (categoricalIsometry D (transportFormIsometry D B e)))⟩

end Submission.Obl.hs304_localization_witt_kernel_forms.NeutralLift
