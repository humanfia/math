-- Adapted from: here:o217
-- The ambient restriction comparison and the constant-restriction adjunction
-- are adapted from o166/x0611, b60178b,
-- Submission/Obl/hs304_concrete_character_measures/RestrictionComparison.lean
-- and OpenConstantNormalization.lean. restrictionDerivedIso also follows
-- o177/x0622 OpenRestrictionUniqueness.lean (0da4e964171f6b588d2d6abfda488f2485bcc19b).
-- The coefficient multiplier is adapted
-- from o217/x0777 bba377a, RestrictedOrbit.lean.
import Submission.Lib.HS304CharacterGeometry
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304TestTopology.OpenExtension
import Submission.Lib.HS304TestTopology.SheafMultiplier
import Submission.Lib.HS304CompactSourceFunctors.OpenRestriction
import Mathlib.CategoryTheory.Adjunction.Unique

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Lib.HS304SheetGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance sourceDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance sourceTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance sourceLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance sourceRestrictionAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
local instance sourceRestrictionExact {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- The cochain comparison identifies the supplied restriction functor. -/
def restrictionDerivedIso {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (R : OpenRestriction X U i hi) :
    R.functor ≅ (openSheafRestriction i hi).rightDerivedFunctorPlus :=
  (Localization.fullyFaithfulWhiskeringLeft
    (DerivedCategory.Plus.Q (C := RealSheaf X.top))
    (CochainComplex.Plus.quasiIso (RealSheaf X.top)) (Ambient U.top)).preimageIso
      (R.comparison.symm ≪≫
        (Submission.Lib.HS304CompactSourceFunctors.ambientOpenRestriction X U i hi).comparison)

private def terminalOpens (X : TopCat.{0}) : IsTerminal (⊤ : Opens X) :=
  IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)

/-- The sectionwise restriction adjunction. -/
def openRestrictionAdjunction (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    hi.sheafPullback (ModuleCat.{0} R) ⊣ TopCat.Sheaf.pushforward (ModuleCat.{0} R) i := by
  letI := hi.functor_isContinuous
  exact hi.isOpenMap.adjunction.sheafPushforwardContinuous
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

/-- Restriction of canonical constants, with the adjunction normalization. -/
def openConstantIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} R) ⋙
        hi.sheafPullback (ModuleCat.{0} R) ≅
      constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} R) :=
  Adjunction.leftAdjointUniq
    ((constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} R)
      (terminalOpens Y)).comp (openRestrictionAdjunction R i hi))
    (constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat.{0} R) (terminalOpens X))

/-- Multiplication by the specified locally constant unit on complex coefficients. -/
def complexMultiplier (X : TopCat.{0}) (u : LocallyConstant X Circle) :
    Submission.Lib.HS304CoefficientSheaf.locallyConstantModuleSheaf ℂ ℂ X ≅
      Submission.Lib.HS304CoefficientSheaf.locallyConstantModuleSheaf ℂ ℂ X := by
  let η : Submission.Lib.HS304CoefficientSheaf.locallyConstantModulePresheaf ℂ ℂ X ≅
      Submission.Lib.HS304CoefficientSheaf.locallyConstantModulePresheaf ℂ ℂ X :=
    NatIso.ofComponents
      (fun O => (Submission.Lib.HS304Characters.circleMultiplyLinear
        (u.comap ⟨Subtype.val, continuous_subtype_val⟩)).toModuleIso)
      (by intro O P i; ext s x; rfl)
  exact (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X)
    (ModuleCat.{0} ℂ)).preimageIso η

/-- The inclusion of any specified source open. -/
def sourceInclusion {j : ℕ} (U : Opens (TestSpace.sphere (2 * j + 3)).top) :
    C((openSpace (TestSpace.sphere (2 * j + 3)) U).top,
      (TestSpace.sphere (2 * j + 3)).top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem sourceInclusion_open {j : ℕ}
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) :
    Topology.IsOpenEmbedding (sourceInclusion U) :=
  U.isOpen.isOpenEmbedding_subtypeVal

/-- The actual source plane, restricted using the specified duality functors. -/
def sourceForm {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top) :=
  (T.localTheory.restrict (TestSpace.sphere (2 * j + 3))
      (openSpace (TestSpace.sphere (2 * j + 3)) U) (sourceInclusion U)
      (sourceInclusion_open U)).toDualityFunctor.mapForm
    ((T.inclusionDuality (TestSpace.sphere (2 * j + 3))).toDualityFunctor.mapForm
      (spherePlane T))

/-- The coefficient comparison is pinned by the two axes and cochain restriction. -/
def sourceCoefficientIso {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] :
    (localInclusion (T.localData (openSpace (TestSpace.sphere (2 * j + 3)) U))).obj
        (sourceForm T U).obj ≅
      (DerivedCategory.Plus.singleFunctor
        (RealSheaf (openSpace (TestSpace.sphere (2 * j + 3)) U).top) 0).obj
          (Submission.Lib.HS304SheafCharacters.complexPlaneModuleSheaf
            (openSpace (TestSpace.sphere (2 * j + 3)) U).top) := by
  let S := TestSpace.sphere (2 * j + 3)
  let Z := openSpace S U
  let i := sourceInclusion U
  let hi := sourceInclusion_open U
  let R := T.localTheory.ambientRestriction S Z i hi
  let J := localInclusion (T.localData Z)
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf Z.top) 0
  exact (T.localTheory.restrictionUnderlying S Z i hi).app
      ((T.inclusionDuality S).functor.obj (spherePlane T).obj) ≪≫
    R.functor.mapIso ((localInclusion (T.localData S)).mapIso
      ((T.inclusionUnderlying S).app (spherePlane T).obj)) ≪≫
    R.functor.mapIso (asIso (planeCoefficientMap T)) ≪≫
    (restrictionDerivedIso i hi R).app (Chart.coefficient S.top) ≪≫
    Submission.Lib.HS304DerivedSheaves.exactDerivedSingleIso
      (openSheafRestriction i hi) 0
      ((constantSheaf (Opens.grothendieckTopology S.top) (ModuleCat.{0} ℝ)).obj
        Submission.Lib.HS304SheafCharacters.realComplexPlaneModule) ≪≫
    F.mapIso ((openConstantIso ℝ (TopCat.ofHom i) hi).app
      Submission.Lib.HS304SheafCharacters.realComplexPlaneModule) ≪≫
    F.mapIso (Submission.Lib.HS304SheafCharacters.restrictedConstantSheafLocallyConstantIso
      ℂ Z.top (algebraMap ℝ ℂ))

/-- The literal native lift of a locally constant source circle multiplier.
No pairing preservation assertion is built into this definition. -/
def sourceCircleIso {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (u : LocallyConstant U Circle) :
    (sourceForm T U).obj ≅ (sourceForm T U).obj := by
  let Z := openSpace (TestSpace.sphere (2 * j + 3)) U
  let J := localInclusion (T.localData Z)
  let F := DerivedCategory.Plus.singleFunctor (RealSheaf Z.top) 0
  let e := sourceCoefficientIso T U
  exact J.preimageIso (e ≪≫
    F.mapIso ((Submission.Lib.HS304SheafCharacters.moduleSheafRestrictScalars
      (algebraMap ℝ ℂ) Z.top).mapIso (complexMultiplier Z.top u)) ≪≫ e.symm)

/-- Preservation of the exact restricted source pairing by that specified map. -/
def SourcePreserves {j : ℕ} (T : Geometry j)
    (U : Opens (TestSpace.sphere (2 * j + 3)).top)
    [IsIso (planeCoefficientMap T)] (u : LocallyConstant U Circle) : Prop :=
  (sourceCircleIso T U u).hom ≫ (sourceForm T U).pairing.hom ≫
    (T.localTheory.duality (openSpace (TestSpace.sphere (2 * j + 3)) U)).map
      (sourceCircleIso T U u).hom = (sourceForm T U).pairing.hom

end
end Submission.Lib.HS304SheetGeometry
