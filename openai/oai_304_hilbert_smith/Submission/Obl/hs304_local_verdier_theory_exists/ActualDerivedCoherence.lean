import Submission.Obl.hs304_local_verdier_theory_exists.ActualBoundedModelCoherence
import Submission.Obl.hs304_local_verdier_theory_exists.ActualDerivedOperations
import Submission.Obl.hs304_local_verdier_theory_exists.DescentComposition
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrier

/-! The original proper/open pairing laws on the actual normalized bounded
derived operations, through their specified model quotient factorizations. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance derivedCoherenceDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance derivedCoherenceAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X
local instance derivedCoherencePushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (Geometric.flasquePushforward (K := ℝ) f).Additive := flasquePushforward_additive f
local instance derivedCoherenceOpenAdditive {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : IsOpenEmbedding i) :
    (Geometric.flasqueOpenRestriction (K := ℝ) i hi).Additive := flasqueOpenRestriction_additive i hi

def actualModelDenominators (X : TestSpace) :=
  (MorphismProperty.isomorphisms (BoundedFullCarrier (RealSheaf X.top))).inverseImage
    (boundedCoefficientDerivedFunctor (Geometric.flasqueSheaves ℝ X.top))

theorem actualModelsLocalization (j : ℕ) (X : TestSpace) :
    (actualNormalizedModelsToDerived j X).functor.IsLocalization (actualModelDenominators X) :=
  boundedCoefficientDerivedFunctor_isLocalization (Geometric.flasqueSheaves ℝ X.top)
    (fun A hA => @actualFlabby_contains_injectives X A hA)

/-- The SAME proper model factorization used in constructing the actual weak functor. -/
def actualProperModelFactorization (j : ℕ) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (hf : IsProperMap f) :
    (actualNormalizedBoundedFlabbyProper j X Y f hf).functor ⋙
        (actualNormalizedModelsToDerived j Y).functor ≅
      (actualNormalizedModelsToDerived j X).functor ⋙ actualFlabbyProperDerivedFunctor X Y f hf :=
  (derivedCoefficientOperationFac (Geometric.flasqueSheaves ℝ X.top)
    (Geometric.flasqueSheaves ℝ Y.top) (Geometric.flasquePushforward (K := ℝ) (TopCat.ofHom f))
    (actualFlabbyProperHomotopy_bounded X Y f hf)
    (fun {_ _} g hg => actualFlabbyProperCochain_map_isIso X Y f g hg)
    (fun A hA => @actualFlabby_contains_injectives X A hA)).symm

/-- The SAME actual open model factorization. -/
def actualOpenModelFactorization (j : ℕ) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) :
    (actualNormalizedBoundedFlabbyOpen j X U i hi).functor ⋙
        (actualNormalizedModelsToDerived j U).functor ≅
      (actualNormalizedModelsToDerived j X).functor ⋙ actualFlabbyOpenDerivedFunctor X U i hi :=
  (derivedCoefficientOperationFac (Geometric.flasqueSheaves ℝ X.top)
    (Geometric.flasqueSheaves ℝ U.top) (Geometric.flasqueOpenRestriction (K := ℝ) (TopCat.ofHom i) hi)
    (actualFlabbyOpenHomotopy_bounded X U i hi)
    (fun {_ _} g hg => actualFlabbyOpenCochain_map_isIso X U i hi g hg)
    (fun A hA => @actualFlabby_contains_injectives X A hA)).symm

/-- Actual derived proper identity preserves the specified normalized pairing. -/
def actualNormalizedDerivedProperIdentity (j : ℕ) (X : TestSpace)
    (h : IsProperMap (ContinuousMap.id X.top)) :
    BidualityFunctor.IdentityComparison
      (actualNormalizedDerivedProper j X X (ContinuousMap.id X.top) h) := by
  let Q := actualNormalizedModelsToDerived j X
  let W := actualModelDenominators X
  let F := actualNormalizedBoundedFlabbyProper j X X (ContinuousMap.id X.top) h
  letI : Q.functor.IsLocalization W := actualModelsLocalization j X
  letI : Q.functor.EssSurj := Localization.essSurj Q.functor W
  let a := ((actualNormalizedBoundedProperIdentity j X h).compatible.whiskerRight Q).trans
    (BidualityFunctor.CompatibleIso.leftUnitor Q)
  exact descendedIdentityComparisonOfModels Q (F.comp Q)
    (actualFlabbyProperDerivedFunctor X X (ContinuousMap.id X.top) h)
    (actualProperModelFactorization j X X (ContinuousMap.id X.top) h) a
    (Localization.fullyFaithfulWhiskeringLeft Q.functor.op W.op (BoundedFullCarrier (RealSheaf X.top)))
    (Localization.fullyFaithfulWhiskeringLeft Q.functor W (BoundedFullCarrier (RealSheaf X.top)))

/-- Actual derived open identity retains the original geometric identity. -/
def actualNormalizedDerivedOpenIdentity (j : ℕ) (X : TestSpace)
    (h : IsOpenEmbedding (ContinuousMap.id X.top)) :
    BidualityFunctor.IdentityComparison
      (actualNormalizedDerivedOpen j X X (ContinuousMap.id X.top) h) := by
  let Q := actualNormalizedModelsToDerived j X
  let W := actualModelDenominators X
  let F := actualNormalizedBoundedFlabbyOpen j X X (ContinuousMap.id X.top) h
  letI : Q.functor.IsLocalization W := actualModelsLocalization j X
  letI : Q.functor.EssSurj := Localization.essSurj Q.functor W
  let a := ((actualNormalizedBoundedOpenIdentity j X h).compatible.whiskerRight Q).trans
    (BidualityFunctor.CompatibleIso.leftUnitor Q)
  exact descendedIdentityComparisonOfModels Q (F.comp Q)
    (actualFlabbyOpenDerivedFunctor X X (ContinuousMap.id X.top) h)
    (actualOpenModelFactorization j X X (ContinuousMap.id X.top) h) a
    (Localization.fullyFaithfulWhiskeringLeft Q.functor.op W.op (BoundedFullCarrier (RealSheaf X.top)))
    (Localization.fullyFaithfulWhiskeringLeft Q.functor W (BoundedFullCarrier (RealSheaf X.top)))

/-- Composition of the actual derived proper operations has exactly the
pairing descended from the original ordinary proper composition square. -/
def actualNormalizedDerivedProperComposition (j : ℕ) (X Y Z : TestSpace)
    (q : C(X.top, Y.top)) (r : C(Y.top, Z.top))
    (hq : IsProperMap q) (hr : IsProperMap r) (hqr : IsProperMap (r.comp q)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedDerivedProper j X Y q hq).comp
        (actualNormalizedDerivedProper j Y Z r hr))
      (actualNormalizedDerivedProper j X Z (r.comp q) hqr) := by
  let Q₀ := actualNormalizedModelsToDerived j X
  let Q₁ := actualNormalizedModelsToDerived j Y
  let Q₂ := actualNormalizedModelsToDerived j Z
  let W₀ := actualModelDenominators X
  let W₁ := actualModelDenominators Y
  letI : Q₀.functor.IsLocalization W₀ := actualModelsLocalization j X
  letI : Q₁.functor.IsLocalization W₁ := actualModelsLocalization j Y
  letI : Q₀.functor.EssSurj := Localization.essSurj Q₀.functor W₀
  letI : Q₁.functor.EssSurj := Localization.essSurj Q₁.functor W₁
  let F := actualNormalizedBoundedFlabbyProper j X Y q hq
  let G := actualNormalizedBoundedFlabbyProper j Y Z r hr
  let K := actualNormalizedBoundedFlabbyProper j X Z (r.comp q) hqr
  let H := actualFlabbyProperDerivedFunctor X Y q hq
  let I := actualFlabbyProperDerivedFunctor Y Z r hr
  let J := actualFlabbyProperDerivedFunctor X Z (r.comp q) hqr
  let p := actualProperModelFactorization j X Y q hq
  let t := actualProperModelFactorization j Y Z r hr
  let h₀ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor.op W₀.op (BoundedFullCarrier (RealSheaf Y.top))
  let h₁ := Localization.fullyFaithfulWhiskeringLeft Q₁.functor.op W₁.op (BoundedFullCarrier (RealSheaf Z.top))
  let h₂ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor.op W₀.op (BoundedFullCarrier (RealSheaf Z.top))
  let h₃ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor W₀ (BoundedFullCarrier (RealSheaf Z.top))
  let a := descendedCompositionCompatibleIso Q₀ Q₁ Q₂ F G H I p t h₀ h₁ h₂ h₃
  let s := composeModelFactorization Q₀.functor Q₁.functor Q₂.functor F.functor G.functor H I p t
  let b := descendedCompatibleIsoOfModels Q₀ ((F.comp G).comp Q₂) (K.comp Q₂) (H ⋙ I) J s
    (actualProperModelFactorization j X Z (r.comp q) hqr)
    ((actualNormalizedBoundedProperComposition j X Y Z q r hq hr hqr).whiskerRight Q₂) h₂ h₃
  exact a.trans b

/-- The prescribed open composition descends with its original pairing. -/
def actualNormalizedDerivedOpenComposition (j : ℕ) (Y X Z : TestSpace)
    (i : C(X.top, Y.top)) (k : C(Z.top, X.top))
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (i.comp k)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedDerivedOpen j Y X i hi).comp
        (actualNormalizedDerivedOpen j X Z k hk))
      (actualNormalizedDerivedOpen j Y Z (i.comp k) hik) := by
  let Q₀ := actualNormalizedModelsToDerived j Y
  let Q₁ := actualNormalizedModelsToDerived j X
  let Q₂ := actualNormalizedModelsToDerived j Z
  let W₀ := actualModelDenominators Y
  let W₁ := actualModelDenominators X
  letI : Q₀.functor.IsLocalization W₀ := actualModelsLocalization j Y
  letI : Q₁.functor.IsLocalization W₁ := actualModelsLocalization j X
  letI : Q₀.functor.EssSurj := Localization.essSurj Q₀.functor W₀
  letI : Q₁.functor.EssSurj := Localization.essSurj Q₁.functor W₁
  let F := actualNormalizedBoundedFlabbyOpen j Y X i hi
  let G := actualNormalizedBoundedFlabbyOpen j X Z k hk
  let K := actualNormalizedBoundedFlabbyOpen j Y Z (i.comp k) hik
  let H := actualFlabbyOpenDerivedFunctor Y X i hi
  let I := actualFlabbyOpenDerivedFunctor X Z k hk
  let J := actualFlabbyOpenDerivedFunctor Y Z (i.comp k) hik
  let p := actualOpenModelFactorization j Y X i hi
  let t := actualOpenModelFactorization j X Z k hk
  let h₀ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor.op W₀.op (BoundedFullCarrier (RealSheaf X.top))
  let h₁ := Localization.fullyFaithfulWhiskeringLeft Q₁.functor.op W₁.op (BoundedFullCarrier (RealSheaf Z.top))
  let h₂ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor.op W₀.op (BoundedFullCarrier (RealSheaf Z.top))
  let h₃ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor W₀ (BoundedFullCarrier (RealSheaf Z.top))
  let a := descendedCompositionCompatibleIso Q₀ Q₁ Q₂ F G H I p t h₀ h₁ h₂ h₃
  let s := composeModelFactorization Q₀.functor Q₁.functor Q₂.functor F.functor G.functor H I p t
  let b := descendedCompatibleIsoOfModels Q₀ ((F.comp G).comp Q₂) (K.comp Q₂) (H ⋙ I) J s
    (actualOpenModelFactorization j Y Z (i.comp k) hik)
    ((actualNormalizedBoundedOpenComposition j Y X Z i k hi hk hik).whiskerRight Q₂) h₂ h₃
  exact a.trans b

/-- The actual proper/open base-change isomorphism preserves the descended
normalized pairing, using both specified model factorizations. -/
def actualNormalizedDerivedOpenProperBaseChange (j : ℕ) (X Y X' Y' : TestSpace)
    (f : C(X.top, Y.top)) (g : C(X'.top, Y'.top))
    (i : C(X'.top, X.top)) (k : C(Y'.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g) (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedDerivedProper j X Y f hf).comp
        (actualNormalizedDerivedOpen j Y Y' k hk))
      ((actualNormalizedDerivedOpen j X X' i hi).comp
        (actualNormalizedDerivedProper j X' Y' g hg)) := by
  let Q₀ := actualNormalizedModelsToDerived j X
  let Q₁ := actualNormalizedModelsToDerived j Y
  let Q₂ := actualNormalizedModelsToDerived j X'
  let Q₃ := actualNormalizedModelsToDerived j Y'
  let W₀ := actualModelDenominators X
  let W₁ := actualModelDenominators Y
  let W₂ := actualModelDenominators X'
  letI : Q₀.functor.IsLocalization W₀ := actualModelsLocalization j X
  letI : Q₁.functor.IsLocalization W₁ := actualModelsLocalization j Y
  letI : Q₂.functor.IsLocalization W₂ := actualModelsLocalization j X'
  letI : Q₀.functor.EssSurj := Localization.essSurj Q₀.functor W₀
  letI : Q₁.functor.EssSurj := Localization.essSurj Q₁.functor W₁
  letI : Q₂.functor.EssSurj := Localization.essSurj Q₂.functor W₂
  let F := actualNormalizedBoundedFlabbyProper j X Y f hf
  let K := actualNormalizedBoundedFlabbyOpen j Y Y' k hk
  let I := actualNormalizedBoundedFlabbyOpen j X X' i hi
  let G := actualNormalizedBoundedFlabbyProper j X' Y' g hg
  let Hf := actualFlabbyProperDerivedFunctor X Y f hf
  let Hk := actualFlabbyOpenDerivedFunctor Y Y' k hk
  let Hi := actualFlabbyOpenDerivedFunctor X X' i hi
  let Hg := actualFlabbyProperDerivedFunctor X' Y' g hg
  let pf := actualProperModelFactorization j X Y f hf
  let pk := actualOpenModelFactorization j Y Y' k hk
  let pi := actualOpenModelFactorization j X X' i hi
  let pg := actualProperModelFactorization j X' Y' g hg
  let h₀ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor.op W₀.op (BoundedFullCarrier (RealSheaf Y.top))
  let h₁ := Localization.fullyFaithfulWhiskeringLeft Q₁.functor.op W₁.op (BoundedFullCarrier (RealSheaf Y'.top))
  let h₂ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor.op W₀.op (BoundedFullCarrier (RealSheaf Y'.top))
  let h₃ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor W₀ (BoundedFullCarrier (RealSheaf Y'.top))
  let h₄ := Localization.fullyFaithfulWhiskeringLeft Q₀.functor.op W₀.op (BoundedFullCarrier (RealSheaf X'.top))
  let h₅ := Localization.fullyFaithfulWhiskeringLeft Q₂.functor.op W₂.op (BoundedFullCarrier (RealSheaf Y'.top))
  let a := descendedCompositionCompatibleIso Q₀ Q₁ Q₃ F K Hf Hk pf pk h₀ h₁ h₂ h₃
  let c := descendedCompositionCompatibleIso Q₀ Q₂ Q₃ I G Hi Hg pi pg h₄ h₅ h₂ h₃
  let sl := composeModelFactorization Q₀.functor Q₁.functor Q₃.functor F.functor K.functor Hf Hk pf pk
  let sr := composeModelFactorization Q₀.functor Q₂.functor Q₃.functor I.functor G.functor Hi Hg pi pg
  let b := descendedCompatibleIsoOfModels Q₀ ((F.comp K).comp Q₃) ((I.comp G).comp Q₃)
    (Hf ⋙ Hk) (Hi ⋙ Hg) sl sr
    ((actualNormalizedBoundedOpenProperBaseChange j X Y X' Y' f g i k hf hg hi hk sq).whiskerRight Q₃) h₂ h₃
  exact (a.trans b).trans c.symm

end
end Submission.Obl.hs304_local_verdier_theory_exists
