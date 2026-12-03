import Mathlib
import ChallengeDeps

/-!
Evaluation commutes with alternating faces, and normalized Moore chains
have the same homology as alternating face chains. Both comparisons
are existing Mathlib isomorphisms.
-/

namespace Submission.Obl.hs304_rational_simplicial_bar_exterior_comparison

open CategoryTheory

/-- A row of the alternating face bicomplex is the alternating face
complex after evaluation in the internal chain degree. -/
noncomputable def rowIso
    (X : SimplicialObject (ChainComplex (ModuleCat.{0} ℚ) ℕ)) (p : ℕ) :
    (HomologicalComplex₂.flip
      ((AlgebraicTopology.alternatingFaceMapComplex
        (ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj X)).X p ≅
    (AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} ℚ)).obj
      (X ⋙ HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) p) :=
  (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
    (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) p)).app X

/-- The row homology can equivalently be computed by normalized Moore chains. -/
noncomputable def rowHomologyEquiv
    (X : SimplicialObject (ChainComplex (ModuleCat.{0} ℚ) ℕ)) (p n : ℕ) :
    ((HomologicalComplex₂.flip
      ((AlgebraicTopology.alternatingFaceMapComplex
        (ChainComplex (ModuleCat.{0} ℚ) ℕ)).obj X)).X p).homology n ≃ₗ[ℚ]
    ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
      (X ⋙ HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) p)).homology n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso
      (rowIso X p) ≪≫
    (AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := X ⋙ HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) p)
      |>.toHomologyIso n).symm).toLinearEquiv

end Submission.Obl.hs304_rational_simplicial_bar_exterior_comparison
