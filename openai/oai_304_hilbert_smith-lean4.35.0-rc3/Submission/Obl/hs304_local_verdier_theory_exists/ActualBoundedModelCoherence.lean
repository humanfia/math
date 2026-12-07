import Submission.Obl.hs304_local_verdier_theory_exists.ActualHomotopyCoherence
import Submission.Obl.hs304_local_verdier_theory_exists.RestrictionCoherence

/-! The specified geometric pairing laws on the entire bounded-cohomology
flabby model classes, with their actual normalized evaluations. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance boundedModelCoherenceDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance boundedModelCoherenceAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X

abbrev actualNormalizedFlabbyModelBound (j : ℕ) (X : TestSpace) :=
  normalizedCoefficient_bounds (Geometric.flasqueSheaves ℝ X.top)
    (actualFlabbyBiduality X) j (actualFlabbyHomotopy_bounded X)

/-- Restrict the original proper identity law by cohomological bounds. -/
def actualNormalizedBoundedProperIdentity (j : ℕ) (X : TestSpace)
    (h : IsProperMap (ContinuousMap.id X.top)) :
    BidualityFunctor.IdentityComparison
      (actualNormalizedBoundedFlabbyProper j X X (ContinuousMap.id X.top) h) := by
  let F := actualNormalizedFlabbyProperHomotopy j X X (ContinuousMap.id X.top) h
  exact (actualNormalizedFlabbyProperIdentity j X h).restrict (F := F)
    (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top))
    (actualNormalizedFlabbyModelBound j X)
    (actualFlabbyProperHomotopy_bounded X X (ContinuousMap.id X.top) h)

/-- Restrict the prescribed open identity without replacing its pairing. -/
def actualNormalizedBoundedOpenIdentity (j : ℕ) (X : TestSpace)
    (h : IsOpenEmbedding (ContinuousMap.id X.top)) :
    BidualityFunctor.IdentityComparison
      (actualNormalizedBoundedFlabbyOpen j X X (ContinuousMap.id X.top) h) := by
  let F := actualNormalizedFlabbyOpenHomotopy j X X (ContinuousMap.id X.top) h
  exact (actualNormalizedFlabbyOpenIdentity j X h).restrict (F := F)
    (boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top))
    (actualNormalizedFlabbyModelBound j X)
    (actualFlabbyOpenHomotopy_bounded X X (ContinuousMap.id X.top) h)

/-- Proper composition is compatible on all the actual bounded models. -/
def actualNormalizedBoundedProperComposition (j : ℕ) (X Y Z : TestSpace)
    (q : C(X.top, Y.top)) (r : C(Y.top, Z.top))
    (hq : IsProperMap q) (hr : IsProperMap r) (hqr : IsProperMap (r.comp q)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedBoundedFlabbyProper j X Y q hq).comp
        (actualNormalizedBoundedFlabbyProper j Y Z r hr))
      (actualNormalizedBoundedFlabbyProper j X Z (r.comp q) hqr) := by
  let P := boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)
  let Q := boundedCoefficientModels (Geometric.flasqueSheaves ℝ Y.top)
  let R := boundedCoefficientModels (Geometric.flasqueSheaves ℝ Z.top)
  let F := actualNormalizedFlabbyProperHomotopy j X Y q hq
  let G := actualNormalizedFlabbyProperHomotopy j Y Z r hr
  let H := actualNormalizedFlabbyProperHomotopy j X Z (r.comp q) hqr
  let hF := actualFlabbyProperHomotopy_bounded X Y q hq
  let hG := actualFlabbyProperHomotopy_bounded Y Z r hr
  let hH := actualFlabbyProperHomotopy_bounded X Z (r.comp q) hqr
  let hFG : ∀ K : P.FullSubcategory, R ((F.comp G).functor.obj K.obj) :=
    fun K => hG ⟨F.functor.obj K.obj, hF K⟩
  let a := BidualityFunctor.CompatibleIso.restrictComposition (F := F) (G := G)
    P Q R (actualNormalizedFlabbyModelBound j X) (actualNormalizedFlabbyModelBound j Y)
    (actualNormalizedFlabbyModelBound j Z) hF hG
  let b := (actualNormalizedFlabbyProperComposition j X Y Z q r hq hr hqr).restrict
    (F := F.comp G) (G := H) P R
    (actualNormalizedFlabbyModelBound j X) (actualNormalizedFlabbyModelBound j Z) hFG hH
  exact a.trans b

/-- Open composition retains its specified pairing on bounded models. -/
def actualNormalizedBoundedOpenComposition (j : ℕ) (Y X Z : TestSpace)
    (i : C(X.top, Y.top)) (k : C(Z.top, X.top))
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (i.comp k)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedBoundedFlabbyOpen j Y X i hi).comp
        (actualNormalizedBoundedFlabbyOpen j X Z k hk))
      (actualNormalizedBoundedFlabbyOpen j Y Z (i.comp k) hik) := by
  let P := boundedCoefficientModels (Geometric.flasqueSheaves ℝ Y.top)
  let Q := boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)
  let R := boundedCoefficientModels (Geometric.flasqueSheaves ℝ Z.top)
  let F := actualNormalizedFlabbyOpenHomotopy j Y X i hi
  let G := actualNormalizedFlabbyOpenHomotopy j X Z k hk
  let H := actualNormalizedFlabbyOpenHomotopy j Y Z (i.comp k) hik
  let hF := actualFlabbyOpenHomotopy_bounded Y X i hi
  let hG := actualFlabbyOpenHomotopy_bounded X Z k hk
  let hH := actualFlabbyOpenHomotopy_bounded Y Z (i.comp k) hik
  let hFG : ∀ K : P.FullSubcategory, R ((F.comp G).functor.obj K.obj) :=
    fun K => hG ⟨F.functor.obj K.obj, hF K⟩
  let a := BidualityFunctor.CompatibleIso.restrictComposition (F := F) (G := G)
    P Q R (actualNormalizedFlabbyModelBound j Y) (actualNormalizedFlabbyModelBound j X)
    (actualNormalizedFlabbyModelBound j Z) hF hG
  let b := (actualNormalizedFlabbyOpenComposition j Y X Z i k hi hk hik).restrict
    (F := F.comp G) (G := H) P R
    (actualNormalizedFlabbyModelBound j Y) (actualNormalizedFlabbyModelBound j Z) hFG hH
  exact a.trans b

/-- The prescribed proper/open square remains compatible on all bounded models. -/
def actualNormalizedBoundedOpenProperBaseChange (j : ℕ) (X Y X' Y' : TestSpace)
    (f : C(X.top, Y.top)) (g : C(X'.top, Y'.top))
    (i : C(X'.top, X.top)) (k : C(Y'.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g) (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedBoundedFlabbyProper j X Y f hf).comp
        (actualNormalizedBoundedFlabbyOpen j Y Y' k hk))
      ((actualNormalizedBoundedFlabbyOpen j X X' i hi).comp
        (actualNormalizedBoundedFlabbyProper j X' Y' g hg)) := by
  let P := boundedCoefficientModels (Geometric.flasqueSheaves ℝ X.top)
  let Q := boundedCoefficientModels (Geometric.flasqueSheaves ℝ Y.top)
  let S := boundedCoefficientModels (Geometric.flasqueSheaves ℝ X'.top)
  let R := boundedCoefficientModels (Geometric.flasqueSheaves ℝ Y'.top)
  let F := actualNormalizedFlabbyProperHomotopy j X Y f hf
  let K := actualNormalizedFlabbyOpenHomotopy j Y Y' k hk
  let I := actualNormalizedFlabbyOpenHomotopy j X X' i hi
  let G := actualNormalizedFlabbyProperHomotopy j X' Y' g hg
  let hF := actualFlabbyProperHomotopy_bounded X Y f hf
  let hK := actualFlabbyOpenHomotopy_bounded Y Y' k hk
  let hI := actualFlabbyOpenHomotopy_bounded X X' i hi
  let hG := actualFlabbyProperHomotopy_bounded X' Y' g hg
  let hFK : ∀ A : P.FullSubcategory, R ((F.comp K).functor.obj A.obj) :=
    fun A => hK ⟨F.functor.obj A.obj, hF A⟩
  let hIG : ∀ A : P.FullSubcategory, R ((I.comp G).functor.obj A.obj) :=
    fun A => hG ⟨I.functor.obj A.obj, hI A⟩
  let a := BidualityFunctor.CompatibleIso.restrictComposition (F := F) (G := K)
    P Q R (actualNormalizedFlabbyModelBound j X) (actualNormalizedFlabbyModelBound j Y)
    (actualNormalizedFlabbyModelBound j Y') hF hK
  let b := (actualNormalizedFlabbyOpenProperBaseChange j X Y X' Y' f g i k hf hg hi hk sq).restrict
    (F := F.comp K) (G := I.comp G) P R
    (actualNormalizedFlabbyModelBound j X) (actualNormalizedFlabbyModelBound j Y') hFK hIG
  let c := BidualityFunctor.CompatibleIso.restrictComposition (F := I) (G := G)
    P S R (actualNormalizedFlabbyModelBound j X) (actualNormalizedFlabbyModelBound j X')
    (actualNormalizedFlabbyModelBound j Y') hI hG
  exact (a.trans b).trans c.symm

end
end Submission.Obl.hs304_local_verdier_theory_exists
