import Submission.Obl.hs304_local_verdier_theory_exists.ActualLocalOperations
import Submission.Obl.hs304_local_verdier_theory_exists.ActualDerivedCoherence
import Submission.Obl.hs304_local_verdier_theory_exists.BoundedCarrierCoherence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section
local instance localCoherenceDerived (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) :=
  derivedChoice X.top

/-- The actual proper identity with its original pairing on the local ambient carrier. -/
def actualNormalizedPlusProperIdentity (j : ℕ) (X : TestSpace)
    (h : IsProperMap (ContinuousMap.id X.top)) :
    BidualityFunctor.IdentityComparison
      (actualNormalizedPlusProper j X X (ContinuousMap.id X.top) h) :=
  boundedPlusIdentityComparison (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)
    (actualNormalizedDerivedProperIdentity j X h)

/-- The specified actual open identity on the same carrier. -/
def actualNormalizedPlusOpenIdentity (j : ℕ) (X : TestSpace)
    (h : Topology.IsOpenEmbedding (ContinuousMap.id X.top)) :
    BidualityFunctor.IdentityComparison
      (actualNormalizedPlusOpen j X X (ContinuousMap.id X.top) h) :=
  boundedPlusIdentityComparison (RealSheaf X.top) (actualNormalizedBoundedDerivedBiduality j X)
    (actualNormalizedDerivedOpenIdentity j X h)

/-- Actual proper composition keeps the specified geometric pairing. -/
def actualNormalizedPlusProperComposition (j : ℕ) (X Y Z : TestSpace)
    (f : C(X.top, Y.top)) (g : C(Y.top, Z.top))
    (hf : IsProperMap f) (hg : IsProperMap g) (hgf : IsProperMap (g.comp f)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedPlusProper j X Y f hf).comp (actualNormalizedPlusProper j Y Z g hg))
      (actualNormalizedPlusProper j X Z (g.comp f) hgf) :=
  (boundedPlusCompositionComparison (RealSheaf X.top) (RealSheaf Y.top) (RealSheaf Z.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Y)
    (actualNormalizedBoundedDerivedBiduality j Z)
    (actualNormalizedDerivedProper j X Y f hf) (actualNormalizedDerivedProper j Y Z g hg)).trans
  (boundedPlusCompatibleIso (RealSheaf X.top) (RealSheaf Z.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Z)
    (actualNormalizedDerivedProperComposition j X Y Z f g hf hg hgf))

/-- Actual open composition retains its original pairing isomorphism. -/
def actualNormalizedPlusOpenComposition (j : ℕ) (X U V : TestSpace)
    (i : C(U.top, X.top)) (k : C(V.top, U.top))
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (hik : Topology.IsOpenEmbedding (i.comp k)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedPlusOpen j X U i hi).comp (actualNormalizedPlusOpen j U V k hk))
      (actualNormalizedPlusOpen j X V (i.comp k) hik) :=
  (boundedPlusCompositionComparison (RealSheaf X.top) (RealSheaf U.top) (RealSheaf V.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j U)
    (actualNormalizedBoundedDerivedBiduality j V)
    (actualNormalizedDerivedOpen j X U i hi) (actualNormalizedDerivedOpen j U V k hk)).trans
  (boundedPlusCompatibleIso (RealSheaf X.top) (RealSheaf V.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j V)
    (actualNormalizedDerivedOpenComposition j X U V i k hi hk hik))

/-- The actual proper/open square preserves the specified normalized pairing. -/
def actualNormalizedPlusOpenProperBaseChange (j : ℕ) (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (sq : IsPullback (TopCat.ofHom i) (TopCat.ofHom g) (TopCat.ofHom f) (TopCat.ofHom k)) :
    BidualityFunctor.CompatibleIso
      ((actualNormalizedPlusProper j X Y f hf).comp (actualNormalizedPlusOpen j Y V k hk))
      ((actualNormalizedPlusOpen j X U i hi).comp (actualNormalizedPlusProper j U V g hg)) := by
  let a := boundedPlusCompositionComparison (RealSheaf X.top) (RealSheaf Y.top) (RealSheaf V.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j Y)
    (actualNormalizedBoundedDerivedBiduality j V)
    (actualNormalizedDerivedProper j X Y f hf) (actualNormalizedDerivedOpen j Y V k hk)
  let b := boundedPlusCompatibleIso (RealSheaf X.top) (RealSheaf V.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j V)
    (actualNormalizedDerivedOpenProperBaseChange j X Y U V f g i k hf hg hi hk sq)
  let c := boundedPlusCompositionComparison (RealSheaf X.top) (RealSheaf U.top) (RealSheaf V.top)
    (actualNormalizedBoundedDerivedBiduality j X) (actualNormalizedBoundedDerivedBiduality j U)
    (actualNormalizedBoundedDerivedBiduality j V)
    (actualNormalizedDerivedOpen j X U i hi) (actualNormalizedDerivedProper j U V g hg)
  exact (a.trans b).trans c.symm

end
end Submission.Obl.hs304_local_verdier_theory_exists
