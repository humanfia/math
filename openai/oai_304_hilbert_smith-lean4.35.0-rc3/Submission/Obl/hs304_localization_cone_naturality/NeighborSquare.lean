-- Relocated from same-tree o249/x1216, commit0aa98c50, NeighborSquare.lean.
-- Earlier source credits below are retained.
import Submission.Lib.HS304TranslatedDuality
import Submission.Obl.hs304_open_core_image_duality.ExactFunctor
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons
import Submission.Obl.hs304_sphere_unit_degree.FormIsometries

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_naturality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
  {A : Type u₃} [Category.{v₃} A] [Preadditive A] [HasShift A ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [HasZeroObject A] [Pretriangulated A]
  {D : Duality C} {E : Duality B} {H : Duality A}

/-- The neighboring functor commutes with exact composition by the accepted
translation-coherence theorem. -/
def neighborCompositionComparison (hD : D.IsExact) (hE : E.IsExact) (hH : H.IsExact)
    (F : ExactDualityFunctor D E) (G : ExactDualityFunctor E H) :
    DualityFunctor.CompatibleIso
      ((neighborFunctor hD hE F).toDualityFunctor.comp (neighborFunctor hE hH G).toDualityFunctor)
      (neighborFunctor hD hH (composeExact F G)).toDualityFunctor := by
  let K := composeExact F G
  let e : F.toDualityFunctor.CompositionComparison G.toDualityFunctor K.toDualityFunctor := {
    iso := Iso.refl _
    coherent := by intro X; simp [K, composeExact, DualityFunctor.comp, DualityFunctor.compare] }
  have he : letI := F.commShift; letI := G.commShift; letI := K.commShift;
      NatTrans.CommShift e.iso.hom ℤ := by
    letI := F.commShift
    letI := G.commShift
    change NatTrans.CommShift (𝟙 (F.functor ⋙ G.functor)) ℤ
    infer_instance
  let c := translatedCompositionComparison hD hE hH F G K e he
  exact { iso := c.iso, coherent := c.coherent }

/-- A shift-compatible functor comparison retains its pairing compatibility
in the neighboring dualities. -/
def neighborCompatibleIso (hD : D.IsExact) (hE : E.IsExact)
    (F G : ExactDualityFunctor D E)
    (e : DualityFunctor.CompatibleIso F.toDualityFunctor G.toDualityFunctor)
    (he : letI := F.commShift; letI := G.commShift; NatTrans.CommShift e.iso.hom ℤ) :
    DualityFunctor.CompatibleIso (neighborFunctor hD hE F).toDualityFunctor
      (neighborFunctor hD hE G).toDualityFunctor := by
  let c := translatedCompatibleIso hD hE F G e he
  exact { iso := c.iso, coherent := c.coherent }

universe v₄ u₄

variable {Z : Type u₄} [Category.{v₄} Z] [Preadditive Z] [HasShift Z ℤ]
  [∀ n : ℤ, (shiftFunctor Z n).Additive] [HasZeroObject Z] [Pretriangulated Z]
  {Q : Duality Z}

/-- A shift-compatible square compares the actual iterated neighboring
image forms by an actual isometry. -/
def neighborSquareFormIsometry
    (hD : D.IsExact) (hE : E.IsExact) (hQ : Q.IsExact) (hH : H.IsExact)
    (F : ExactDualityFunctor D E) (G : ExactDualityFunctor E H)
    (I : ExactDualityFunctor D Q) (J : ExactDualityFunctor Q H)
    (c : (F.toDualityFunctor.comp G.toDualityFunctor).CompatibleIso
      (I.toDualityFunctor.comp J.toDualityFunctor))
    (hc : letI := F.commShift; letI := G.commShift;
      letI := I.commShift; letI := J.commShift;
      NatTrans.CommShift (show F.functor ⋙ G.functor ⟶ I.functor ⋙ J.functor from c.iso.hom) ℤ)
    (M : (neighborDuality D hD).Form) :
    ((neighborFunctor hE hH G).mapForm ((neighborFunctor hD hE F).mapForm M)).Isometry
      ((neighborFunctor hQ hH J).mapForm ((neighborFunctor hD hQ I).mapForm M)) := by
  let a := neighborCompositionComparison hD hE hH F G
  let b := neighborCompositionComparison hD hQ hH I J
  let e := neighborCompatibleIso hD hH (composeExact F G) (composeExact I J) c hc
  let k := comparisonTrans a (comparisonTrans e (comparisonSymm b))
  let m := Submission.Obl.hs304_sphere_unit_degree.compatibleIsoFormIsometry k M
  let f := Submission.Obl.hs304_sphere_unit_degree.compFormIsometry
    (neighborFunctor hD hE F).toDualityFunctor (neighborFunctor hE hH G).toDualityFunctor M
  let g := Submission.Obl.hs304_sphere_unit_degree.compFormIsometry
    (neighborFunctor hD hQ I).toDualityFunctor (neighborFunctor hQ hH J).toDualityFunctor M
  exact Submission.Obl.hs304_sphere_unit_degree.formIsometryTrans
    (Submission.Obl.hs304_sphere_unit_degree.formIsometryTrans
      (Submission.Obl.hs304_sphere_unit_degree.formIsometrySymm f) m) g

end

end Submission.Obl.hs304_localization_cone_naturality
