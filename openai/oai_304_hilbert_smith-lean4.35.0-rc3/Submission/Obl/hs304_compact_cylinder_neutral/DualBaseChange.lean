import Submission.Lib.HS304CategoricalForms.RestrictedDuality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral.DualBaseChange

open CategoryTheory Opposite
open Submission.Lib.HS304CategoricalForms

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂]
  {B₁ : Type u₃} [Category.{v₃} B₁]
  {B₂ : Type u₄} [Category.{v₄} B₂]
  {D₁ : Duality C₁} {D₂ : Duality C₂}
  {E₁ : Duality B₁} {E₂ : Duality B₂}

noncomputable section

/-- Conjugating an ordinary functor by the two specified involutions. For a
left adjoint of a duality-preserving pushforward this is its right adjoint. -/
def conjugate (D : Duality C₁) (E : Duality B₁) (L : C₁ ⥤ B₁) : C₁ ⥤ B₁ :=
  D.functor.rightOp ⋙ (L.op ⋙ E.functor)

/-- The opposite form of the specified proper-duality comparison. -/
def rightOpComparison (F : DualityFunctor D₁ D₂) :
    F.functor ⋙ D₂.functor.rightOp ≅ D₁.functor.rightOp ⋙ F.functor.op :=
  NatIso.ofComponents (fun A => (F.compare A).op) (by
    intro A B f
    apply Quiver.Hom.unop_inj
    exact (F.naturality f).symm)

/-- A pullback base-change isomorphism yields the corresponding relative-duality
isomorphism. Thus the duality-defined interval operation on a proper image
reduces to the same operation on the source; no tensor-duality comparison is
assumed. -/
def conjugateSquare (F : DualityFunctor D₁ D₂) (G : DualityFunctor E₁ E₂)
    (L₁ : C₁ ⥤ B₁) (L₂ : C₂ ⥤ B₂)
    (α : F.functor ⋙ L₂ ≅ L₁ ⋙ G.functor) :
    F.functor ⋙ conjugate D₂ E₂ L₂ ≅ conjugate D₁ E₁ L₁ ⋙ G.functor := by
  let αop : F.functor.op ⋙ L₂.op ≅ L₁.op ⋙ G.functor.op :=
    (Functor.opComp _ _).symm ≪≫ (NatIso.op α).symm ≪≫ Functor.opComp _ _
  exact
    (Functor.associator F.functor D₂.functor.rightOp (L₂.op ⋙ E₂.functor)).symm ≪≫
      Functor.isoWhiskerRight (rightOpComparison F) (L₂.op ⋙ E₂.functor) ≪≫
      Functor.associator D₁.functor.rightOp F.functor.op (L₂.op ⋙ E₂.functor) ≪≫
      Functor.isoWhiskerLeft D₁.functor.rightOp
        ((Functor.associator F.functor.op L₂.op E₂.functor).symm ≪≫
          Functor.isoWhiskerRight αop E₂.functor ≪≫
          Functor.associator L₁.op G.functor.op E₂.functor ≪≫
          Functor.isoWhiskerLeft L₁.op G.comparison.symm ≪≫
          (Functor.associator L₁.op E₁.functor G.functor).symm) ≪≫
      (Functor.associator D₁.functor.rightOp (L₁.op ⋙ E₁.functor) G.functor).symm

/-- The comparison retains the actual proper-duality and base-change maps. -/
theorem conjugateSquare_hom_app
    (F : DualityFunctor D₁ D₂) (G : DualityFunctor E₁ E₂)
    (L₁ : C₁ ⥤ B₁) (L₂ : C₂ ⥤ B₂)
    (α : F.functor ⋙ L₂ ≅ L₁ ⋙ G.functor) (A : C₁) :
    (conjugateSquare F G L₁ L₂ α).hom.app A =
      E₂.map (L₂.map (F.compare A).hom) ≫
        E₂.map (α.inv.app (D₁.obj A)) ≫ (G.compare (L₁.obj (D₁.obj A))).inv := by
  simp [conjugateSquare, rightOpComparison, conjugate, Duality.map, Duality.obj]


/-- Object normal forms on a proper-source model propagate to the dual
proper-image generators. Only the two ordinary base-change isomorphisms and
the specified proper-duality comparisons enter this construction. -/
def dualImageNormalForm (F : DualityFunctor D₁ D₂) (G : DualityFunctor E₁ E₂)
    (L₁ J₁ : C₁ ⥤ B₁) (L₂ J₂ : C₂ ⥤ B₂)
    (α : F.functor ⋙ L₂ ≅ L₁ ⋙ G.functor)
    (β : F.functor ⋙ J₂ ≅ J₁ ⋙ G.functor)
    (A : C₁) (V : B₁) (c : L₁.obj A ≅ V)
    (m : J₁.obj (D₁.obj A) ≅ E₁.obj V) :
    J₂.obj (D₂.obj (F.functor.obj A)) ≅
      (conjugate D₂ E₂ L₂).obj (D₂.obj (F.functor.obj A)) :=
  J₂.mapIso (F.compare A).symm ≪≫ β.app (D₁.obj A) ≪≫
    G.functor.mapIso m ≪≫ G.compare V ≪≫
    E₂.functor.mapIso (α.app A ≪≫ G.functor.mapIso c).op ≪≫
    (E₂.functor.mapIso (L₂.mapIso (D₂.eta (F.functor.obj A))).op).symm

end
end Submission.Obl.hs304_compact_cylinder_neutral.DualBaseChange
