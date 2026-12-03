-- Adapted from: here:o166
-- Source: session x0611, commit 026b779, Submission/Obl/hs304_concrete_character_measures/CollapseComparison.lean.
import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Submission.Lib.HS304DerivedSheaves.SheafComposition
import Submission.Lib.HS304TestTopology.DerivedCanonicalConstants
import Submission.Lib.HS304SheafCharacters.RealCharacterSheaf

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304OpenCoefficientTransport

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

def constantPlaneObject (Z : TopCat.{0}) [HasDerivedCategory.{1} (CoeffSheaf ℝ Z)] :
    DerivedSheaves (R := ℝ) Z :=
  (DerivedCategory.Plus.singleFunctor (CoeffSheaf ℝ Z) 0).obj
    (Submission.Lib.HS304TestTopology.constantModuleSheaf ℝ
      Submission.Lib.HS304SheafCharacters.realComplexPlaneModule Z)

variable {S P X U : TopCat.{0}}
  [HasDerivedCategory.{1} (CoeffSheaf ℝ S)] [HasDerivedCategory.{1} (CoeffSheaf ℝ P)]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ X)] [HasDerivedCategory.{1} (CoeffSheaf ℝ U)]

/-- The canonical comparison supplied by the coefficient-one unit for the
collapse. Its invertibility on a punctured target is a geometric assertion. -/
def collapseCoefficientMap (c : S ⟶ P) (f : P ⟶ X) :
    (derivedPushforward (R := ℝ) f).obj (constantPlaneObject P) ⟶
      (derivedPushforward (R := ℝ) (c ≫ f)).obj (constantPlaneObject S) :=
  (derivedPushforward (R := ℝ) f).map
      (Submission.Lib.HS304TestTopology.canonicalConstantDerivedPush ℝ
        Submission.Lib.HS304SheafCharacters.realComplexPlaneModule c) ≫
    (derivedPushforwardCompIso ℝ c f).inv.app (constantPlaneObject S)

/-- The exact morphism whose local invertibility identifies the collapsed
sphere test with the actual proper orbit-coefficient model. -/
def puncturedCollapseCoefficientMap (c : S ⟶ P) (f : P ⟶ X) (i : U ⟶ X) :
    (derivedPullback (R := ℝ) i).obj
        ((derivedPushforward (R := ℝ) f).obj (constantPlaneObject P)) ⟶
      (derivedPullback (R := ℝ) i).obj
        ((derivedPushforward (R := ℝ) (c ≫ f)).obj (constantPlaneObject S)) :=
  (derivedPullback (R := ℝ) i).map (collapseCoefficientMap c f)

variable {Y : TopCat.{0}} [HasDerivedCategory.{1} (CoeffSheaf ℝ Y)]

/-- With `q` the literal orbit map, the source here is `i* Rt* Rq* C`.
All comparisons are the accepted canonical derived composition maps. -/
def orbitCollapseCoefficientMap (c : S ⟶ P) (q : P ⟶ Y) (t : Y ⟶ X) (i : U ⟶ X) :
    (derivedPullback (R := ℝ) i).obj
        ((derivedPushforward (R := ℝ) t).obj
          ((derivedPushforward (R := ℝ) q).obj (constantPlaneObject P))) ⟶
      (derivedPullback (R := ℝ) i).obj
        ((derivedPushforward (R := ℝ) (c ≫ q ≫ t)).obj (constantPlaneObject S)) :=
  (derivedPullback (R := ℝ) i).map
      ((derivedPushforwardCompIso ℝ q t).inv.app (constantPlaneObject P)) ≫
    puncturedCollapseCoefficientMap c (q ≫ t) i

end

end Submission.Lib.HS304OpenCoefficientTransport
