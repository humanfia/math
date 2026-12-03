import Submission.Obl.hs304_local_verdier_theory_exists.ActualDerivedOperations
import Submission.Obl.hs304_local_verdier_theory_exists.QuotientOperationShift
import Submission.Obl.hs304_local_verdier_theory_exists.FlabbyAdditiveCategory

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance actualOperationDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance actualOperationZero (X : TestSpace) :
    HasZeroObject (Geometric.FlasqueSheaf ℝ X.top) := actualFlabby_hasZeroObject X.top
local instance actualOperationBinary (X : TestSpace) :
    HasBinaryBiproducts (Geometric.FlasqueSheaf ℝ X.top) := actualFlabby_hasBinaryBiproducts X.top
local instance actualOperationPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Geometric.flasquePushforward (K := ℝ) f).Additive := flasquePushforward_additive f
local instance actualOperationOpenAdditive {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    (Geometric.flasqueOpenRestriction (K := ℝ) i hi).Additive := flasqueOpenRestriction_additive i hi

/-- Native covariant shifts on the existing localized proper operation. -/
abbrev actualFlabbyProperDerivedCommShift (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualFlabbyProperDerivedFunctor X Y f hf).CommShift ℤ :=
  derivedCoefficientOperationCommShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f))
    (actualFlabbyProperHomotopy_bounded X Y f hf)
    (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)

/-- The actual proper operation preserves distinguished bounded derived triangles. -/
theorem actualFlabbyProperDerived_isTriangulated (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    letI := actualFlabbyProperDerivedCommShift X Y f hf
    (actualFlabbyProperDerivedFunctor X Y f hf).IsTriangulated :=
  derivedCoefficientOperation_isTriangulated (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ Y.top)
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f))
    (actualFlabbyProperHomotopy_bounded X Y f hf)
    (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)

/-- Native covariant shifts on the existing localized open operation. -/
abbrev actualFlabbyOpenDerivedCommShift (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualFlabbyOpenDerivedFunctor X U i hi).CommShift ℤ :=
  derivedCoefficientOperationCommShift (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi)
    (actualFlabbyOpenHomotopy_bounded X U i hi)
    (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)

/-- The actual open operation preserves distinguished bounded derived triangles. -/
theorem actualFlabbyOpenDerived_isTriangulated (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    letI := actualFlabbyOpenDerivedCommShift X U i hi
    (actualFlabbyOpenDerivedFunctor X U i hi).IsTriangulated :=
  derivedCoefficientOperation_isTriangulated (Geometric.flasqueSheaves ℝ X.top) (Geometric.flasqueSheaves ℝ U.top)
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi)
    (actualFlabbyOpenHomotopy_bounded X U i hi)
    (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
    (fun F hF => @actualFlabby_contains_injectives X F hF)

end
end Submission.Obl.hs304_local_verdier_theory_exists
