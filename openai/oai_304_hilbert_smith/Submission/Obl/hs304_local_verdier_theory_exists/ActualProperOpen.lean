import Submission.Obl.hs304_local_verdier_theory_exists.GeometricComparisons
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.TransportBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.BidualityFunctorIso

/-! Actual proper/open coefficient functors for the compact-cutoff weak duality. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Geometric
noncomputable section

variable {K : Type} [Field K] {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]

local instance coefficientFlasque (Z : TopCat.{0}) (F : FlasqueSheaf K Z) :
    TopCat.Sheaf.IsFlasque F.obj := F.property

local instance coefficientDualFlasque (Z : TopCat.{0}) [T2Space Z] [LocallyCompactSpace Z]
    (F : Z.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque (compactDualSheaf F) := compactDualSheaf_isFlasque F

local instance coefficientOpenFlasque (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    (F : Y.Sheaf (ModuleCat.{0} K)) [TopCat.Sheaf.IsFlasque F] :
    TopCat.Sheaf.IsFlasque ((hi.sheafPullback (ModuleCat.{0} K)).obj F) :=
  openRestriction_isFlasque i hi F

/-- The actual proper sheaf comparison lifted through the full flabby inclusion. -/
def coefficientProperComparison (q : X ⟶ Y) (hq : IsProperMap q) :
    (flasqueCompactBiduality (K := K) (X := X)).functor ⋙ flasquePushforward q ≅
      (flasquePushforward q).op ⋙ (flasqueCompactBiduality (K := K) (X := Y)).functor :=
  ((flasqueSheaves K Y).fullyFaithfulι.whiskeringRight (FlasqueSheaf K X)ᵒᵖ).preimageIso
    (compactDualSheafProperNatIso q hq).symm

theorem coefficientProperComparison_hom (q : X ⟶ Y) (hq : IsProperMap q)
    (F : FlasqueSheaf K X) :
    (flasqueSheaves K Y).ι.map ((coefficientProperComparison q hq).hom.app (op F)) =
      (compactDualSheafProperIso F.obj q hq).inv :=
  congr_app (((flasqueSheaves K Y).fullyFaithfulι.whiskeringRight
    (FlasqueSheaf K X)ᵒᵖ).map_preimage
      (X := (flasqueCompactBiduality (K := K) (X := X)).functor ⋙ flasquePushforward q)
      (Y := (flasquePushforward q).op ⋙ (flasqueCompactBiduality (K := K) (X := Y)).functor)
      (compactDualSheafProperNatIso (K := K) q hq).inv) (op F)

theorem coefficientProperComparison_inv (q : X ⟶ Y) (hq : IsProperMap q)
    (F : FlasqueSheaf K X) :
    (flasqueSheaves K Y).ι.map ((coefficientProperComparison q hq).inv.app (op F)) =
      (compactDualSheafProperIso F.obj q hq).hom :=
  congr_app (((flasqueSheaves K Y).fullyFaithfulι.whiskeringRight
    (FlasqueSheaf K X)ᵒᵖ).map_preimage
      (X := (flasquePushforward q).op ⋙ (flasqueCompactBiduality (K := K) (X := Y)).functor)
      (Y := (flasqueCompactBiduality (K := K) (X := X)).functor ⋙ flasquePushforward q)
      (compactDualSheafProperNatIso (K := K) q hq).hom) (op F)

/-- Proper pushforward preserves the SAME actual compact-cutoff evaluation. -/
def coefficientProperBidualityFunctor (q : X ⟶ Y) (hq : IsProperMap q) :
    BidualityFunctor (flasqueCompactBiduality (K := K) (X := X))
      (flasqueCompactBiduality (K := K) (X := Y)) :=
  BidualityFunctor.ofEvaluationPullback (flasquePushforward q)
    (coefficientProperComparison q hq) (by
      intro F
      let G := ((flasquePushforward q).op ⋙
        (flasqueCompactBiduality (K := K) (X := Y)).functor).obj (op F)
      letI : TopCat.Sheaf.IsFlasque ((flasqueSheaves K Y).ι.obj G) := G.property
      apply ObjectProperty.hom_ext
      change (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).map (compactBidualEvaluation F.obj) ≫
          (flasqueSheaves K Y).ι.map ((coefficientProperComparison q hq).hom.app
            (op ((flasqueCompactBiduality (K := K) (X := X)).obj F))) ≫
          compactDualSheafMap ((flasqueSheaves K Y).ι.map
            ((coefficientProperComparison q hq).inv.app (op F))) =
        compactBidualEvaluation ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F.obj)
      rw [coefficientProperComparison_hom, coefficientProperComparison_inv]
      exact compactBidualEvaluation_proper F.obj q hq)

/-- The actual open comparison lifted through the same full inclusion. -/
def coefficientOpenComparison (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (flasqueCompactBiduality (K := K) (X := Y)).functor ⋙ flasqueOpenRestriction i hi ≅
      (flasqueOpenRestriction i hi).op ⋙ (flasqueCompactBiduality (K := K) (X := X)).functor :=
  ((flasqueSheaves K X).fullyFaithfulι.whiskeringRight (FlasqueSheaf K Y)ᵒᵖ).preimageIso
    (compactDualSheafOpenRestrictionNatIso i hi).symm

theorem coefficientOpenComparison_hom (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    (F : FlasqueSheaf K Y) :
    (flasqueSheaves K X).ι.map ((coefficientOpenComparison i hi).hom.app (op F)) =
      (compactDualSheafOpenRestrictionIso i hi F.obj).inv :=
  congr_app (((flasqueSheaves K X).fullyFaithfulι.whiskeringRight
    (FlasqueSheaf K Y)ᵒᵖ).map_preimage
      (X := (flasqueCompactBiduality (K := K) (X := Y)).functor ⋙ flasqueOpenRestriction i hi)
      (Y := (flasqueOpenRestriction i hi).op ⋙ (flasqueCompactBiduality (K := K) (X := X)).functor)
      (compactDualSheafOpenRestrictionNatIso (K := K) i hi).inv) (op F)

theorem coefficientOpenComparison_inv (i : X ⟶ Y) (hi : IsOpenEmbedding i)
    (F : FlasqueSheaf K Y) :
    (flasqueSheaves K X).ι.map ((coefficientOpenComparison i hi).inv.app (op F)) =
      (compactDualSheafOpenRestrictionIso i hi F.obj).hom :=
  congr_app (((flasqueSheaves K X).fullyFaithfulι.whiskeringRight
    (FlasqueSheaf K Y)ᵒᵖ).map_preimage
      (X := (flasqueOpenRestriction i hi).op ⋙ (flasqueCompactBiduality (K := K) (X := X)).functor)
      (Y := (flasqueCompactBiduality (K := K) (X := Y)).functor ⋙ flasqueOpenRestriction i hi)
      (compactDualSheafOpenRestrictionNatIso (K := K) i hi).hom) (op F)

/-- Open restriction preserves the SAME actual compact-cutoff evaluation. -/
def coefficientOpenBidualityFunctor (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    BidualityFunctor (flasqueCompactBiduality (K := K) (X := Y))
      (flasqueCompactBiduality (K := K) (X := X)) :=
  BidualityFunctor.ofEvaluationPullback (flasqueOpenRestriction i hi)
    (coefficientOpenComparison i hi) (by
      intro F
      let G := ((flasqueOpenRestriction i hi).op ⋙
        (flasqueCompactBiduality (K := K) (X := X)).functor).obj (op F)
      letI : TopCat.Sheaf.IsFlasque ((flasqueSheaves K X).ι.obj G) := G.property
      apply ObjectProperty.hom_ext
      change (hi.sheafPullback (ModuleCat.{0} K)).map (compactBidualEvaluation F.obj) ≫
          (flasqueSheaves K X).ι.map ((coefficientOpenComparison i hi).hom.app
            (op ((flasqueCompactBiduality (K := K) (X := Y)).obj F))) ≫
          compactDualSheafMap ((flasqueSheaves K X).ι.map
            ((coefficientOpenComparison i hi).inv.app (op F))) =
        compactBidualEvaluation ((hi.sheafPullback (ModuleCat.{0} K)).obj F.obj)
      rw [coefficientOpenComparison_hom, coefficientOpenComparison_inv]
      exact compactBidualEvaluation_openRestriction i hi F.obj)

/-- Sheafification's canonical raw comparison respects the transported cutoff
evaluation itself, before any reflexivity restriction. -/
theorem coefficientRawEvaluationComparison
    (Z : TopCat.{0}) [T2Space Z] [LocallyCompactSpace Z] (F : FlasqueSheaf K Z) :
    (rawFlasqueCompactBiduality (K := K) (X := Z)).evaluation.app F ≫
        (rawFlasqueCompactDualIso.app
          (op ((rawFlasqueCompactBiduality (K := K) (X := Z)).obj F))).hom =
      (flasqueCompactBiduality (K := K) (X := Z)).evaluation.app F ≫
        (flasqueCompactBiduality (K := K) (X := Z)).map
          (rawFlasqueCompactDualIso.app (op F)).hom := by
  simp [rawFlasqueCompactBiduality, bidualityOfIso, bidualEvaluationOfIso,
    flasqueCompactBiduality,
    Submission.Lib.HS304CategoricalForms.Biduality.map,
    Submission.Lib.HS304CategoricalForms.Biduality.obj, Category.assoc]

/-- Identity comparison from the actual raw presentation to the cutoff sheaf. -/
def coefficientRawToCompact (Z : TopCat.{0}) [T2Space Z] [LocallyCompactSpace Z] :
    BidualityFunctor (rawFlasqueCompactBiduality (K := K) (X := Z))
      (flasqueCompactBiduality (K := K) (X := Z)) :=
  BidualityFunctor.identityOfComparison rawFlasqueCompactDualIso
    (coefficientRawEvaluationComparison Z)

/-- The inverse identity comparison retains the same transported evaluation. -/
def coefficientCompactToRaw (Z : TopCat.{0}) [T2Space Z] [LocallyCompactSpace Z] :
    BidualityFunctor (flasqueCompactBiduality (K := K) (X := Z))
      (rawFlasqueCompactBiduality (K := K) (X := Z)) :=
  BidualityFunctor.identityOfComparisonSymm rawFlasqueCompactDualIso
    (coefficientRawEvaluationComparison Z)

/-- Actual proper pushforward for the EXACT raw biduality used by the geometric
bounded-model construction. The evaluation is transported, never replaced. -/
def rawCoefficientProperBidualityFunctor (q : X ⟶ Y) (hq : IsProperMap q) :
    BidualityFunctor (rawFlasqueCompactBiduality (K := K) (X := X))
      (rawFlasqueCompactBiduality (K := K) (X := Y)) := by
  let F := ((coefficientRawToCompact (K := K) X).comp
    (coefficientProperBidualityFunctor q hq)).comp (coefficientCompactToRaw (K := K) Y)
  let p : F.functor ≅ flasquePushforward q :=
    Functor.rightUnitor ((𝟭 (FlasqueSheaf K X)) ⋙ flasquePushforward q) ≪≫
      Functor.leftUnitor (flasquePushforward q)
  exact F.transport p

/-- Actual open restriction for that SAME raw weak biduality. -/
def rawCoefficientOpenBidualityFunctor (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    BidualityFunctor (rawFlasqueCompactBiduality (K := K) (X := Y))
      (rawFlasqueCompactBiduality (K := K) (X := X)) := by
  let F := ((coefficientRawToCompact (K := K) Y).comp
    (coefficientOpenBidualityFunctor i hi)).comp (coefficientCompactToRaw (K := K) X)
  let p : F.functor ≅ flasqueOpenRestriction i hi :=
    Functor.rightUnitor ((𝟭 (FlasqueSheaf K Y)) ⋙ flasqueOpenRestriction i hi) ≪≫
      Functor.leftUnitor (flasqueOpenRestriction i hi)
  exact F.transport p

end
end Submission.Obl.hs304_local_verdier_theory_exists
