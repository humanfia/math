import Submission.Obl.hs304_local_verdier_theory_exists.ActualHomotopyOperations
import Submission.Obl.hs304_local_verdier_theory_exists.RawCoefficientCoherence
import Submission.Obl.hs304_local_verdier_theory_exists.MirrorCoherence

/-! The specified geometric pairing laws for the actual normalized homotopy operations. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Topology
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
noncomputable section
local instance homotopyCoherenceT2 (X : TestSpace) : T2Space X.top := testSpace_t2 X
local instance homotopyCoherenceLC (X : TestSpace) : LocallyCompactSpace X.top := testSpace_locallyCompact X
local instance homotopyCoherenceRawAdditive (Z : TopCat.{0}) [T2Space Z] [LocallyCompactSpace Z] :
    (Geometric.rawFlasqueCompactBiduality (K := ℝ) (X := Z)).functor.Additive := by
  letI : (Geometric.rawCompactDualFunctor (K := ℝ) (X := Z)).Additive :=
    Geometric.rawCompactDualFunctor_additive
  change (Geometric.rawFlasqueCompactDualEndofunctor (K := ℝ) (X := Z)).Additive
  dsimp [Geometric.rawFlasqueCompactDualEndofunctor]
  infer_instance

/-- Proper identity, with the original ordinary geometric pairing. -/
def actualNormalizedFlabbyProperIdentity (j : ℕ) (X : TestSpace)
    (h : IsProperMap (ContinuousMap.id X.top)) :
    BidualityFunctor.IdentityComparison
      (actualNormalizedFlabbyProperHomotopy j X X (ContinuousMap.id X.top) h) := by
  let F := rawCoefficientProperBidualityFunctor (K := ℝ) (𝟙 X.top) h
  letI : F.functor.Additive := flasquePushforward_additive (𝟙 X.top)
  exact mirrorHomotopyIdentityComparison F (rawCoefficientProperIdentity (K := ℝ) h)
    (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩

/-- Open identity, retaining the specified sectionwise identity isomorphism. -/
def actualNormalizedFlabbyOpenIdentity (j : ℕ) (X : TestSpace)
    (h : IsOpenEmbedding (ContinuousMap.id X.top)) :
    BidualityFunctor.IdentityComparison
      (actualNormalizedFlabbyOpenHomotopy j X X (ContinuousMap.id X.top) h) := by
  let F := rawCoefficientOpenBidualityFunctor (K := ℝ) (𝟙 X.top) h
  letI : F.functor.Additive := flasqueOpenRestriction_additive (𝟙 X.top) h
  exact mirrorHomotopyIdentityComparison F (rawCoefficientOpenIdentity (K := ℝ) h)
    (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩

/-- Actual proper composition preserves the same normalized pairings. -/
def actualNormalizedFlabbyProperComposition (j : ℕ) (X Y Z : TestSpace)
    (q : C(X.top, Y.top)) (r : C(Y.top, Z.top))
    (hq : IsProperMap q) (hr : IsProperMap r) (hqr : IsProperMap (r.comp q)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedFlabbyProperHomotopy j X Y q hq).comp
        (actualNormalizedFlabbyProperHomotopy j Y Z r hr))
      (actualNormalizedFlabbyProperHomotopy j X Z (r.comp q) hqr) := by
  let F := rawCoefficientProperBidualityFunctor (K := ℝ) (TopCat.ofHom q) hq
  let G := rawCoefficientProperBidualityFunctor (K := ℝ) (TopCat.ofHom r) hr
  let H := rawCoefficientProperBidualityFunctor (K := ℝ) (TopCat.ofHom (r.comp q)) hqr
  letI : F.functor.Additive := flasquePushforward_additive (TopCat.ofHom q)
  letI : G.functor.Additive := flasquePushforward_additive (TopCat.ofHom r)
  letI : H.functor.Additive := flasquePushforward_additive (TopCat.ofHom (r.comp q))
  letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
  let a := mirrorHomotopyCompositionCompatibleIso F G (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩
  let b := mirrorHomotopyCompatibleIso
    (rawCoefficientProperComposition (K := ℝ) (TopCat.ofHom q) (TopCat.ofHom r) hq hr hqr)
    (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩
  exact a.trans b

/-- Actual open composition retains the original sectionwise composition iso. -/
def actualNormalizedFlabbyOpenComposition (j : ℕ) (Y X Z : TestSpace)
    (i : C(X.top, Y.top)) (k : C(Z.top, X.top))
    (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k) (hik : IsOpenEmbedding (i.comp k)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedFlabbyOpenHomotopy j Y X i hi).comp
        (actualNormalizedFlabbyOpenHomotopy j X Z k hk))
      (actualNormalizedFlabbyOpenHomotopy j Y Z (i.comp k) hik) := by
  let F := rawCoefficientOpenBidualityFunctor (K := ℝ) (TopCat.ofHom i) hi
  let G := rawCoefficientOpenBidualityFunctor (K := ℝ) (TopCat.ofHom k) hk
  let H := rawCoefficientOpenBidualityFunctor (K := ℝ) (TopCat.ofHom (i.comp k)) hik
  letI : F.functor.Additive := flasqueOpenRestriction_additive (TopCat.ofHom i) hi
  letI : G.functor.Additive := flasqueOpenRestriction_additive (TopCat.ofHom k) hk
  letI : H.functor.Additive := flasqueOpenRestriction_additive (TopCat.ofHom (i.comp k)) hik
  letI : (F.comp G).functor.Additive := inferInstanceAs (F.functor ⋙ G.functor).Additive
  let a := mirrorHomotopyCompositionCompatibleIso F G (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩
  let b := mirrorHomotopyCompatibleIso
    (rawCoefficientOpenComposition (K := ℝ) (TopCat.ofHom i) (TopCat.ofHom k) hi hk hik)
    (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩
  exact a.trans b

/-- Proper/open base change for the actual normalized native homotopy operations. -/
def actualNormalizedFlabbyOpenProperBaseChange (j : ℕ) (X Y X' Y' : TestSpace)
    (f : C(X.top, Y.top)) (g : C(X'.top, Y'.top))
    (i : C(X'.top, X.top)) (k : C(Y'.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g) (hi : IsOpenEmbedding i) (hk : IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedFlabbyProperHomotopy j X Y f hf).comp
        (actualNormalizedFlabbyOpenHomotopy j Y Y' k hk))
      ((actualNormalizedFlabbyOpenHomotopy j X X' i hi).comp
        (actualNormalizedFlabbyProperHomotopy j X' Y' g hg)) := by
  let F := rawCoefficientProperBidualityFunctor (K := ℝ) (TopCat.ofHom f) hf
  let K := rawCoefficientOpenBidualityFunctor (K := ℝ) (TopCat.ofHom k) hk
  let I := rawCoefficientOpenBidualityFunctor (K := ℝ) (TopCat.ofHom i) hi
  let G := rawCoefficientProperBidualityFunctor (K := ℝ) (TopCat.ofHom g) hg
  letI : F.functor.Additive := flasquePushforward_additive (TopCat.ofHom f)
  letI : K.functor.Additive := flasqueOpenRestriction_additive (TopCat.ofHom k) hk
  letI : I.functor.Additive := flasqueOpenRestriction_additive (TopCat.ofHom i) hi
  letI : G.functor.Additive := flasquePushforward_additive (TopCat.ofHom g)
  letI : (F.comp K).functor.Additive := inferInstanceAs (F.functor ⋙ K.functor).Additive
  letI : (I.comp G).functor.Additive := inferInstanceAs (I.functor ⋙ G.functor).Additive
  let a := mirrorHomotopyCompositionCompatibleIso F K (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩
  let b := mirrorHomotopyCompatibleIso
    (rawCoefficientOpenProperBaseChange (K := ℝ) (TopCat.ofHom f) (TopCat.ofHom g)
      (TopCat.ofHom i) (TopCat.ofHom k) hf hg hi hk sq)
    (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩
  let c := mirrorHomotopyCompositionCompatibleIso I G (2 * j + 3 : ℤ) ⟨(j : ℤ) + 1, by omega⟩
  exact (a.trans b).trans c.symm

end
end Submission.Obl.hs304_local_verdier_theory_exists
