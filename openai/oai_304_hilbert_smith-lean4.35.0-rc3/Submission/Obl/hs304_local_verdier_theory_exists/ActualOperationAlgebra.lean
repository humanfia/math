import Submission.Obl.hs304_local_verdier_theory_exists.ActualNativeOperations
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear

/-! Addition and actual real coefficient scalars for the localized proper/open operations. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_source_bounded
noncomputable section
local instance operationAlgebraDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance operationAlgebraSheaf (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance operationAlgebraAmbient (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance operationAlgebraInclusionLinear {C : Type*} [Category* C] [Preadditive C]
    [Linear ℝ C] (P : ObjectProperty C) : P.ι.Linear ℝ where map_smul := by intros; rfl
local instance operationAlgebraToAmbientAdditive (X : TopCat.{0}) :
    (boundedFullToAmbient X).Additive where map_add := by intros; rfl
local instance operationAlgebraToAmbientLinear (X : TopCat.{0}) :
    (boundedFullToAmbient X).Linear ℝ where map_smul := by intros; rfl
local instance operationAlgebraToAmbientFaithful (X : TopCat.{0}) :
    (boundedFullToAmbient X).Faithful where
  map_injective h := by
    apply ObjectProperty.hom_ext
    exact congrArg (fun a => a.hom) h
local instance operationAlgebraToFullAdditive (X : TopCat.{0}) :
    (boundedAmbientToFull X).Additive where map_add := by intros; rfl
local instance operationAlgebraToFullLinear (X : TopCat.{0}) :
    (boundedAmbientToFull X).Linear ℝ where map_smul := by intros; rfl

section General
variable (X Y : TestSpace)
    (F : Geometric.FlasqueSheaf ℝ X.top ⥤ Geometric.FlasqueSheaf ℝ Y.top) [F.Additive]
    (G : RealSheaf X.top ⥤ RealSheaf Y.top) [G.Additive]
    (e : F ⋙ (Geometric.flasqueSheaves ℝ Y.top).ι ≅ (Geometric.flasqueSheaves ℝ X.top).ι ⋙ G)
    (hBound : ∀ K : (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)).FullSubcategory,
      boundedCoefficientModels (Geometric.flasqueSheaves ℝ Y.top)
        ((F.mapHomotopyCategory (.up ℤ)).obj K.obj))
    (hF : ∀ ⦃I J : CochainComplex (Geometric.FlasqueSheaf ℝ X.top) ℤ⦄ (g : I ⟶ J),
      IsIso (DerivedCategory.Q.map
        (((Geometric.flasqueSheaves ℝ X.top).ι.mapHomologicalComplex (.up ℤ)).map g)) →
      IsIso (DerivedCategory.Q.map
        (((Geometric.flasqueSheaves ℝ Y.top).ι.mapHomologicalComplex (.up ℤ)).map
          ((F.mapHomologicalComplex (.up ℤ)).map g))))

include G e in
/-- Addition is retained by the same actual localization, detected through
the natural native comparison and two faithful bounded-carrier inclusions. -/
theorem actualCoefficientDerivedFunctor_additive :
    (derivedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top)
      (Geometric.flasqueSheaves ℝ Y.top) F hBound hF
      (fun A hA => @actualFlabby_contains_injectives X A hA)).Additive := by
  let L := boundedAmbientToFull X.top
  let H := derivedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top)
    (Geometric.flasqueSheaves ℝ Y.top) F hBound hF
    (fun A hA => @actualFlabby_contains_injectives X A hA)
  let K := boundedFullToAmbient Y.top
  letI : L.Full := (boundedAmbientToFullFullyFaithful X.top).full
  letI : L.EssSurj := boundedAmbientToFull_essSurj X.top
  letI : ((L ⋙ H) ⋙ K).Additive :=
    Functor.additive_of_iso (actualCoefficientNativeComparison X Y F G e hBound hF).symm
  letI : (L ⋙ H).Additive := Functor.additive_of_comp_faithful (L ⋙ H) K
  exact L.additive_of_full_essSurj_comp H

include G e in
/-- Real scalarity is transported along the SAME native comparison. -/
theorem actualCoefficientDerivedFunctor_linear [G.Linear ℝ] :
    (derivedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top)
      (Geometric.flasqueSheaves ℝ Y.top) F hBound hF
      (fun A hA => @actualFlabby_contains_injectives X A hA)).Linear ℝ := by
  let L := boundedAmbientToFull X.top
  let H := derivedCoefficientOperation (Geometric.flasqueSheaves ℝ X.top)
    (Geometric.flasqueSheaves ℝ Y.top) F hBound hF
    (fun A hA => @actualFlabby_contains_injectives X A hA)
  let K := boundedFullToAmbient Y.top
  letI : L.EssSurj := boundedAmbientToFull_essSurj X.top
  letI : G.rightDerivedFunctorPlus.Linear ℝ := rightDerivedFunctorPlus_linear ℝ G
  letI : ((L ⋙ H) ⋙ K).Linear ℝ :=
    Functor.linear_of_iso ℝ (actualCoefficientNativeComparison X Y F G e hBound hF).symm
  letI : (L ⋙ H).Linear ℝ := ⟨by
    intro A B f r
    apply K.map_injective
    rw [K.map_smul]
    exact ((L ⋙ H) ⋙ K).map_smul r f⟩
  exact linear_of_essSurj_comp ℝ L H

end General

local instance operationAlgebraPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive where map_add := by intros; rfl
local instance operationAlgebraPushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Linear ℝ where map_smul := by intros; rfl
local instance operationAlgebraFlabbyPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Geometric.flasquePushforward (K := ℝ) f).Additive := flasquePushforward_additive f
local instance operationAlgebraOpenAdditive {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Additive := openRestrictionAdditive i hi
local instance operationAlgebraOpenLinear {X U : TestSpace}
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (openSheafRestriction i hi).Linear ℝ where map_smul := by intros; rfl
local instance operationAlgebraFlabbyOpenAdditive {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    (Geometric.flasqueOpenRestriction (K := ℝ) i hi).Additive := flasqueOpenRestriction_additive i hi

theorem actualFlabbyProperDerivedFunctor_additive (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualFlabbyProperDerivedFunctor X Y f hf).Additive :=
  actualCoefficientDerivedFunctor_additive X Y
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f))
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom f)) (Iso.refl _)
    (actualFlabbyProperHomotopy_bounded X Y f hf)
    (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)

theorem actualFlabbyProperDerivedFunctor_linear (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualFlabbyProperDerivedFunctor X Y f hf).Linear ℝ :=
  actualCoefficientDerivedFunctor_linear X Y
    (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f))
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.ofHom f)) (Iso.refl _)
    (actualFlabbyProperHomotopy_bounded X Y f hf)
    (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)

theorem actualFlabbyOpenDerivedFunctor_additive (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualFlabbyOpenDerivedFunctor X U i hi).Additive :=
  actualCoefficientDerivedFunctor_additive X U
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi)
    (openSheafRestriction i hi) (Iso.refl _)
    (actualFlabbyOpenHomotopy_bounded X U i hi)
    (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)

theorem actualFlabbyOpenDerivedFunctor_linear (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) :
    (actualFlabbyOpenDerivedFunctor X U i hi).Linear ℝ :=
  actualCoefficientDerivedFunctor_linear X U
    (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi)
    (openSheafRestriction i hi) (Iso.refl _)
    (actualFlabbyOpenHomotopy_bounded X U i hi)
    (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)

end
end Submission.Obl.hs304_local_verdier_theory_exists
