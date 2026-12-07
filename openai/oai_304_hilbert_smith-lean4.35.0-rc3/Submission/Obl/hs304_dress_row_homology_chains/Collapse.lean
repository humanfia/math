import Mathlib
import ChallengeDeps

/- Adapted from this LOT tree, obligation o099, session x0350, commit f9bc01a,
   Submission/Obl/hs304_mapping_path_dress_bicomplex/Collapse.lean. The model comparison in Dress.lean
   also credits x0397, commit 366431d. These helpers were shared before
   gate acceptance and are checked as part of this obligation. -/

/-! The iterated homology of a simplicial chain complex with constant homology. -/

noncomputable section

open CategoryTheory AlgebraicTopology

namespace Submission.Obl.hs304_dress_row_homology_chains

variable {C : Type*} [Category* C] [Abelian C]

/-- If a simplicial chain complex has constant `q`th homology, its vertical
homology complex is the alternating constant complex. -/
def homologyAlternatingIso (A : SimplicialObject (ChainComplex C ℕ))
    (q : ℕ) (Q : C)
    (e : ((SimplicialObject.whiskering _ _).obj
      (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) q)).obj A ≅
      (Functor.const _).obj Q) :
    ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) q).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj ((alternatingFaceMapComplex _).obj A) ≅
      ChainComplex.alternatingConst.obj Q :=
  (alternatingFaceMapComplexCompMapHomologicalComplexIso
    (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) q)).app A ≪≫
    (alternatingFaceMapComplex C).mapIso e ≪≫
    alternatingFaceMapComplexConst.app Q

end Submission.Obl.hs304_dress_row_homology_chains
