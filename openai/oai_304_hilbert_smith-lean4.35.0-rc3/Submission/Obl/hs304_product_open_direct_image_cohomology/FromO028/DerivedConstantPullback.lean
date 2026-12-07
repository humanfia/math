-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/DerivedConstantPullback.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.ConstantPullback
import Submission.Lib.HS304DerivedSheaves.DerivedPullback

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open CategoryTheory
open Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- The actual bounded-below inverse image of canonical constant coefficients
is canonical constant coefficients, for every continuous map. The ordinary
comparison is normalized by the actual adjunction units. -/
def derivedConstantPullbackIso (R : Type) [Ring R] (A : ModuleCat.{0} R)
    {X Y : TopCat.{0}} [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    [HasDerivedCategory (Y.Sheaf (ModuleCat.{0} R))] (f : X ⟶ Y) :
    (Submission.Lib.HS304DerivedSheaves.derivedPullback (R := R) f).obj
        ((DerivedCategory.Plus.singleFunctor (Y.Sheaf (ModuleCat.{0} R)) 0).obj
          (constantModuleSheaf R A Y)) ≅
      (DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} R)) 0).obj
        (constantModuleSheaf R A X) :=
  Submission.Lib.HS304DerivedSheaves.derivedPullbackSingleIso f 0 (constantModuleSheaf R A Y) ≪≫
    (DerivedCategory.Plus.singleFunctor (X.Sheaf (ModuleCat.{0} R)) 0).mapIso
      ((constantModulePullbackIso R f).app A)

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
