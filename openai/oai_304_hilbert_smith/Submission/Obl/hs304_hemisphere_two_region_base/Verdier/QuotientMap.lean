-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/Verdier/QuotientMap.lean; only the namespace is renamed.
-- Adapted from this LOT tree, obligation o242, session x1074, branch x1074
-- at 9b45f530; source: Submission/Obl/hs304_translated_pole_localization_data/Verdier/QuotientMap.lean. Earlier credits are retained.
import Submission.Obl.hs304_hemisphere_two_region_base.Verdier.Native
import Submission.Obl.hs304_hemisphere_two_region_base.Verdier.ComparisonDescent
import Submission.Obl.hs304_open_core_image_duality.ExactFunctor
import Submission.Obl.hs304_open_core_image_duality.FunctorComparisons

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_hemisphere_two_region_base.Verdier

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

universe v u v' u'

variable {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C]
  {B : Type 1} [Category.{1} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [IsTriangulated B]
  (P : ObjectProperty C) [P.IsTriangulated]
  (Q : ObjectProperty B) [Q.IsTriangulated]
  (D : Duality C) (hD : D.IsExact) (hP : ∀ X, P X → P (D.obj X))
  (E : Duality B) (hE : E.IsExact) (hQ : ∀ X, Q X → Q (E.obj X))
  (F : ExactDualityFunctor D E)

/-- The original exact functor followed by the actual target projection. -/
def quotientMapComposite : ExactDualityFunctor D (nativeQuotientDuality Q E hE hQ) :=
  composeExact F (nativeQuotientFunctor Q E hE hQ)

/-- Mapping supported objects to supported objects is enough for the
composite to invert the actual source cone class. -/
theorem quotientMapComposite_inverts
    (hF : ∀ X, P X → Q (F.functor.obj X)) :
    P.trW.IsInvertedBy (quotientMapComposite Q D E hE hQ F).functor := by
  letI := F.commShift
  intro X Y f hf
  obtain ⟨Z, g, h, hT, hZ⟩ := hf
  have hcone : Q.trW (F.functor.map f) :=
    ⟨F.functor.obj Z, F.functor.map g,
      (F.functor.mapTriangle.obj (Triangle.mk f g h)).mor₃,
      F.distinguished (Triangle.mk f g h) hT, hF Z hZ⟩
  change IsIso (Q.trW.Q.map (F.functor.map f))
  exact Localization.inverts Q.trW.Q Q.trW _ hcone

/-- The comparison of two native support quotients is an actual exact
duality functor, constructed by categorical localization. -/
def nativeQuotientMap (hF : ∀ X, P X → Q (F.functor.obj X)) :
    ExactDualityFunctor (nativeQuotientDuality P D hD hP)
      (nativeQuotientDuality Q E hE hQ) :=
  nativeLiftedExactFunctor P D hD hP (nativeQuotientDuality Q E hE hQ)
    (quotientMapComposite Q D E hE hQ F)
    (quotientMapComposite_inverts P Q D E hE hQ F hF)

/-- Its exact factorization square with the two specified projections. -/
def nativeQuotientMapFac (hF : ∀ X, P X → Q (F.functor.obj X)) :
    P.trW.Q ⋙ (nativeQuotientMap P Q D hD hP E hE hQ F hF).functor ≅
      F.functor ⋙ Q.trW.Q :=
  nativeLiftedFunctorFac P D hD hP (nativeQuotientDuality Q E hE hQ)
    (quotientMapComposite Q D E hE hQ F)
    (quotientMapComposite_inverts P Q D E hE hQ F hF)

/-- The factorization retains the actual pairing comparisons. -/
def nativeQuotientMapComparison (hF : ∀ X, P X → Q (F.functor.obj X)) :
    DualityFunctor.CompatibleIso
      ((nativeQuotientFunctor P D hD hP).toDualityFunctor.comp
        (nativeQuotientMap P Q D hD hP E hE hQ F hF).toDualityFunctor)
      (quotientMapComposite Q D E hE hQ F).toDualityFunctor where
  iso := nativeQuotientMapFac P Q D hD hP E hE hQ F hF
  coherent := (nativeLiftedCompositionComparison P D hD hP
    (nativeQuotientDuality Q E hE hQ) (quotientMapComposite Q D E hE hQ F)
    (quotientMapComposite_inverts P Q D E hE hQ F hF)).coherent

/-- The descended comparison square commutes with every selected shift. -/
theorem nativeQuotientMapComparison_shift (hF : ∀ X, P X → Q (F.functor.obj X)) :
    letI : ((nativeQuotientFunctor P D hD hP).toDualityFunctor.comp
      (nativeQuotientMap P Q D hD hP E hE hQ F hF).toDualityFunctor).functor.CommShift ℤ :=
      (composeExact (nativeQuotientFunctor P D hD hP)
        (nativeQuotientMap P Q D hD hP E hE hQ F hF)).commShift
    letI : (quotientMapComposite Q D E hE hQ F).functor.CommShift ℤ :=
      (quotientMapComposite Q D E hE hQ F).commShift
    NatTrans.CommShift (nativeQuotientMapComparison P Q D hD hP E hE hQ F hF).iso.hom ℤ := by
  letI : (nativeQuotientFunctor P D hD hP).functor.IsLocalization P.trW := by
    change P.trW.Q.IsLocalization P.trW
    infer_instance
  exact Submission.Lib.HS304CharacterRefinement.liftFac_commShift
    (nativeQuotientFunctor P D hD hP) (quotientMapComposite Q D E hE hQ F) P.trW
    (quotientMapComposite_inverts P Q D E hE hQ F hF)

variable {F}

/-- A coherent comparison of the original exact functors descends to the
actual quotient models. This is the naturality needed for comparison rows. -/
def nativeQuotientMapCompatible
    (G : ExactDualityFunctor D E)
    (hF : ∀ X, P X → Q (F.functor.obj X))
    (hG : ∀ X, P X → Q (G.functor.obj X))
    (e : DualityFunctor.CompatibleIso F.toDualityFunctor G.toDualityFunctor) :
    DualityFunctor.CompatibleIso
      (nativeQuotientMap P Q D hD hP E hE hQ F hF).toDualityFunctor
      (nativeQuotientMap P Q D hD hP E hE hQ G hG).toDualityFunctor := by
  let cF := nativeQuotientMapComparison P Q D hD hP E hE hQ F hF
  let cG := nativeQuotientMapComparison P Q D hD hP E hE hQ G hG
  let c := comparisonTrans cF
    (comparisonTrans (comparisonPostcompose e (nativeQuotientFunctor Q E hE hQ).toDualityFunctor)
      (comparisonSymm cG))
  exact quotientCompatibleIsoLift P D hD hP (nativeQuotientDuality Q E hE hQ)
    _ _ c

end
end Submission.Obl.hs304_hemisphere_two_region_base.Verdier
