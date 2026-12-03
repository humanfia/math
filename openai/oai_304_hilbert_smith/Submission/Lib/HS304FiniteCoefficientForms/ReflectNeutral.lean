-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
-- Reused from the same LOT tree, o175, session x0639, commit 96542b3,
-- Submission/Obl/hs304_semialgebraic_sphere_rational_line/ReflectNeutral.lean.
-- The triangle comparison adapts the same-tree o028/x0406 WittFunctor.lean,
-- as preserved by o028/x0121 b50ed3c. All native transport now uses the accepted library.
-- The reflection argument below is new in this obligation.
import Submission.Lib.HS304SemialgebraicWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt

universe v v' u u'

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [HasShift C' ℤ]
  [HasZeroObject C'] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
variable {D : Duality C} {E : Duality C'} (F : ExactDualityFunctor D E)
  [F.functor.Full] [F.functor.Faithful]

/-- A local lagrangian whose underlying object comes from the source lifts
through a fully faithful exact duality functor. The connecting square is
reflected along with the distinguished triangle. -/
theorem neutral_of_lagrangian_on_image (A : D.Form) (M : C)
    (i : F.functor.obj M ⟶ F.functor.obj A.obj)
    (δ : E.obj (F.functor.obj M) ⟶ (F.functor.obj M)⟦(1 : ℤ)⟧)
    (hT : (F.mapForm A).lagrangianTriangle (F.functor.obj M) i δ ∈ distTriang C')
    (hδ : δ ≫ ((E.eta (F.functor.obj M)).hom)⟦(1 : ℤ)⟧' =
      (E.dualTriangle ((F.mapForm A).lagrangianTriangle (F.functor.obj M) i δ)).mor₃) :
    A.IsNeutral := by
  letI := F.commShift
  letI := E.commShift
  letI : F.functor.IsTriangulated := ⟨F.distinguished⟩
  let i₀ : M ⟶ A.obj := F.functor.preimage i
  let δ₀ : D.obj M ⟶ M⟦(1 : ℤ)⟧ := F.functor.preimage
    ((F.compare M).hom ≫ δ ≫ (F.functor.commShiftIso (1 : ℤ)).inv.app M)
  have hi : F.functor.map i₀ = i := F.functor.map_preimage i
  have hd : F.functor.map δ₀ =
      (F.compare M).hom ≫ δ ≫ (F.functor.commShiftIso (1 : ℤ)).inv.app M :=
    F.functor.map_preimage _
  let T := A.lagrangianTriangle M i₀ δ₀
  let L := (F.mapForm A).lagrangianTriangle (F.functor.obj M) i δ
  -- Construct the image triangle comparison before source neutrality is known.
  let e : L ≅ F.functor.mapTriangle.obj T := Triangle.isoMk _ _
    (Iso.refl _) (Iso.refl _) (F.compare M).symm (by
      change i ≫ 𝟙 _ = 𝟙 _ ≫ F.functor.map i₀
      simp only [Category.comp_id, Category.id_comp, hi]) (by
      change ((F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫
        E.map i) ≫ (F.compare M).inv =
        𝟙 _ ≫ F.functor.map (A.pairing.hom ≫ D.map i₀)
      rw [← hi, Category.id_comp, Functor.map_comp, Category.assoc, Category.assoc,
        ← reassoc_of% (F.naturality i₀), Iso.hom_inv_id, Category.comp_id]) (by
      change δ ≫ (𝟙 _)⟦(1 : ℤ)⟧' = (F.compare M).inv ≫
        (F.functor.map δ₀ ≫ (F.functor.commShiftIso (1 : ℤ)).hom.app M)
      rw [CategoryTheory.Functor.map_id, Category.comp_id, hd]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app]
      exact (Category.comp_id δ).symm)
  have hT₀ : T ∈ distTriang C := by
    rw [← F.functor.map_distinguished_iff]
    exact isomorphic_distinguished _ hT _ e.symm
  refine ⟨{
    obj := M
    inclusion := i₀
    connecting := δ₀
    distinguished := hT₀
    selfdual := ?_ }⟩
  let Lw : (F.mapForm A).Lagrangian :=
    { obj := F.functor.obj M
      inclusion := i
      connecting := δ
      distinguished := hT
      selfdual := hδ }
  letI : (Submission.Lib.HS304SemialgebraicWitt.categoricalDuality E).functor.CommShift ℤ :=
    E.commShift
  let t := (Submission.Lib.HS304SemialgebraicWitt.categoricalLagrangian (F.mapForm A) Lw).selfdualIso
  let s : F.functor.mapTriangle.obj T ≅ E.dualTriangle (F.functor.mapTriangle.obj T) :=
    e.symm ≪≫ t ≪≫
      (Submission.Lib.HS304SemialgebraicWitt.categoricalDuality E).dualTriangleFunctor.mapIso
        e.symm.op
  exact Submission.Lib.HS304SemialgebraicWitt.native_reflect_selfdual F A M i₀ δ₀ s
    (by
      change 𝟙 _ ≫ (E.eta (F.functor.obj M)).hom ≫ E.map (F.compare M).hom =
        F.functor.map (D.eta M).hom ≫ (F.compare (D.obj M)).hom
      rw [Category.id_comp]
      exact (F.coherent M).symm)
    (by
      change (F.compare M).hom ≫ 𝟙 _ ≫ E.map (𝟙 _) = (F.compare M).hom
      rw [Duality.map_id, Category.id_comp, Category.comp_id])

end
end Submission.Lib.HS304FiniteCoefficientForms
