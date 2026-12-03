-- Relocated from same-tree o249/x1216, commit0aa98c50, ConeFunctoriality.lean.
-- Earlier source credits below are retained.
-- Adapted from same-tree o218/x0781, commit a27641da,
-- ConeFunctoriality.lean. Generalized from chosen library cone forms to
-- arbitrary actual forms satisfying the positive cone square.
import Submission.Lib.HS304TranslatedDuality
import Submission.Obl.hs304_contractible_open_witt_surjectivity.SymmetricFractions

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_naturality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality

noncomputable section

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
  {D : Duality C} {E : Duality B}

/-- Push a possibly singular symmetric pairing through the given comparison. -/
def pushedSymmetricMorphism (F : ExactDualityFunctor D E) {X : C}
    (f : X ⟶ D.obj X) : F.functor.obj X ⟶ E.obj (F.functor.obj X) :=
  F.functor.map f ≫ (F.toDualityFunctor.compare X).hom

theorem pushedSymmetricMorphism_symmetric (F : ExactDualityFunctor D E) {X : C}
    (f : X ⟶ D.obj X) (hf : f = (D.eta X).hom ≫ D.map f) :
    pushedSymmetricMorphism F f = (E.eta (F.functor.obj X)).hom ≫
      E.map (pushedSymmetricMorphism F f) := by
  calc
    _ = F.functor.map ((D.eta X).hom ≫ D.map f) ≫
        (F.toDualityFunctor.compare X).hom :=
      congrArg (fun z => F.functor.map z ≫ (F.toDualityFunctor.compare X).hom) hf
    _ = _ := Submission.Obl.hs304_contractible_open_witt_surjectivity.map_pairing_transpose
      F.toDualityFunctor f

def pushedConeSecond (F : ExactDualityFunctor D E) {X Z : C} (u : D.obj X ⟶ Z) :
    E.obj (F.functor.obj X) ⟶ F.functor.obj Z :=
  (F.toDualityFunctor.compare X).inv ≫ F.functor.map u

def pushedConeConnecting (F : ExactDualityFunctor D E) {X Z : C}
    (δ : Z ⟶ X⟦(1 : ℤ)⟧) : F.functor.obj Z ⟶ (F.functor.obj X)⟦(1 : ℤ)⟧ := by
  letI := F.commShift
  exact F.functor.map δ ≫ (F.functor.commShiftIso (1 : ℤ)).hom.app X

/-- Mapping a cone and identifying its dual endpoint gives an actual
distinguished cone on the pushed symmetric morphism. -/
theorem pushedConeTriangle_distinguished (F : ExactDualityFunctor D E) {X Z : C}
    (f : X ⟶ D.obj X) (u : D.obj X ⟶ Z) (δ : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f u δ ∈ distTriang C) :
    Triangle.mk (pushedSymmetricMorphism F f) (pushedConeSecond F u)
      (pushedConeConnecting F δ) ∈ distTriang B := by
  let := F.commShift
  have ht := F.distinguished _ hT
  apply isomorphic_distinguished _ ht
  refine (Triangle.isoMk
    (F.functor.mapTriangle.obj (Triangle.mk f u δ))
    (Triangle.mk (pushedSymmetricMorphism F f) (pushedConeSecond F u)
      (pushedConeConnecting F δ))
    (Iso.refl _) (F.toDualityFunctor.compare X) (Iso.refl _) ?_ ?_ ?_).symm
  · simp [pushedSymmetricMorphism]
  · simp [pushedConeSecond]
  · simp [pushedConeConnecting]

/-- The pushed pairing retains the positive cone square before reindexing
its dual endpoint. -/
theorem pushed_positiveCone_square (hD : D.IsExact) (hE : E.IsExact)
    (F : ExactDualityFunctor D E) {X : C}
    (A : (neighborDuality D hD).Form)
    (u : D.obj X ⟶ A.obj) (δ : A.obj ⟶ X⟦(1 : ℤ)⟧)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map u =
      δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') :
    ((neighborFunctor hD hE F).mapForm A).pairing.hom ≫
        (neighborDuality E hE).map (F.functor.map u) =
      pushedConeConnecting F δ ≫ ((E.eta (F.functor.obj X)).hom)⟦(1 : ℤ)⟧' ≫
        (E.map (F.compare X).hom)⟦(1 : ℤ)⟧' := by
  let := F.commShift
  have hn : F.functor.map ((neighborDuality D hD).map u) ≫
      (translatedComparison F).hom.app (op (D.obj X)) =
      (translatedComparison F).hom.app (op A.obj) ≫
        (neighborDuality E hE).map (F.functor.map u) :=
    (neighborFunctor hD hE F).toDualityFunctor.naturality u
  have hs := F.functor.commShiftIso_hom_naturality (D.eta X).hom (1 : ℤ)
  change (F.functor.map A.pairing.hom ≫ (translatedComparison F).hom.app (op A.obj)) ≫
    (neighborDuality E hE).map (F.functor.map u) = _
  calc
    _ = F.functor.map (A.pairing.hom ≫ (neighborDuality D hD).map u) ≫
        (translatedComparison F).hom.app (op (D.obj X)) := by
      rw [Functor.map_comp]
      simpa only [Category.assoc] using
        congrArg (fun z => F.functor.map A.pairing.hom ≫ z) hn.symm
    _ = F.functor.map (δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') ≫
        (translatedComparison F).hom.app (op (D.obj X)) := by
      rw [hA]
    _ = F.functor.map δ ≫
        (F.functor.map (((D.eta X).hom)⟦(1 : ℤ)⟧') ≫
          (F.functor.commShiftIso (1 : ℤ)).hom.app (D.obj (D.obj X))) ≫
          ((F.toDualityFunctor.compare (D.obj X)).hom)⟦(1 : ℤ)⟧' := by
      rw [translatedComparison_hom_app, Functor.map_comp]
      simp only [Category.assoc]
    _ = (F.functor.map δ ≫ (F.functor.commShiftIso (1 : ℤ)).hom.app X) ≫
        ((F.functor.map (D.eta X).hom)⟦(1 : ℤ)⟧' ≫
          ((F.toDualityFunctor.compare (D.obj X)).hom)⟦(1 : ℤ)⟧') := by
      rw [hs]
      simp only [Category.assoc]
    _ = (F.functor.map δ ≫ (F.functor.commShiftIso (1 : ℤ)).hom.app X) ≫
        ((E.eta (F.functor.obj X)).hom ≫ E.map (F.toDualityFunctor.compare X).hom)⟦(1 : ℤ)⟧' := by
      rw [← Functor.map_comp, F.coherent X]
    _ = _ := by simp only [pushedConeConnecting, Functor.map_comp, Category.assoc]

/-- Exact duality functors preserve the complete positive cone square,
including the specified duality and shift comparisons. -/
theorem positiveCone_map_square (hD : D.IsExact) (hE : E.IsExact)
    (F : ExactDualityFunctor D E) {X : C}
    (A : (neighborDuality D hD).Form)
    (u : D.obj X ⟶ A.obj) (δ : A.obj ⟶ X⟦(1 : ℤ)⟧)
    (hA : A.pairing.hom ≫ (neighborDuality D hD).map u =
      δ ≫ ((D.eta X).hom)⟦(1 : ℤ)⟧') :
    ((neighborFunctor hD hE F).mapForm A).pairing.hom ≫
        (neighborDuality E hE).map (pushedConeSecond F u) =
      pushedConeConnecting F δ ≫ ((E.eta (F.functor.obj X)).hom)⟦(1 : ℤ)⟧' := by
  have hu : F.functor.map u = (F.compare X).hom ≫ pushedConeSecond F u := by
    simp [pushedConeSecond]
  have h := pushed_positiveCone_square hD hE F A u δ hA
  rw [hu, Duality.map_comp, ← Category.assoc] at h
  apply (cancel_mono ((neighborDuality E hE).map (F.compare X).hom)).mp
  change _ = (pushedConeConnecting F δ ≫ ((E.eta (F.functor.obj X)).hom)⟦(1 : ℤ)⟧') ≫
    (E.map (F.compare X).hom)⟦(1 : ℤ)⟧'
  simpa only [Category.assoc] using h

end

end Submission.Obl.hs304_localization_cone_naturality
