/- Adapted from: here:o054, session x0396, commits through 1a2a9f2. -/

import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains

/-! # Identifications with the curried literal simplicial chain bicomplex -/

open CategoryTheory AlgebraicTopology

namespace Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LiteralChains

noncomputable section

open BisimplicialChains

variable (R : Type) [CommRing R]

/-- The free-module bicomplex agrees with the literal chain bicomplex of a
curried bisimplicial set. -/
def bicomplexIso (X : SimplicialObject SSet.{0}) :
    (bicomplex R).obj (Functor.uncurry.obj X) ≅
      (alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).obj
        (X ⋙ (SSet.chainComplexFunctor.{0} (ModuleCat.{0} R)).obj (ModuleCat.of R R)) :=
  (alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).mapIso
    (Functor.isoWhiskerRight (Functor.currying.unitIso.app X).symm (freeChains R) ≪≫
      Functor.isoWhiskerLeft X (freeChainsIso R))

/-- The corresponding identification of total complexes. -/
def totalIso (X : SimplicialObject SSet.{0}) :
    (totalChains R).obj (Functor.uncurry.obj X) ≅
      HomologicalComplex₂.total
        ((alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).obj
          (X ⋙ (SSet.chainComplexFunctor.{0} (ModuleCat.{0} R)).obj (ModuleCat.of R R)))
        (ComplexShape.down ℕ) :=
  HomologicalComplex₂.total.mapIso (bicomplexIso R X) (ComplexShape.down ℕ)

end

end Submission.Obl.hs304_rational_bisimplicial_diagonal_total.LiteralChains
