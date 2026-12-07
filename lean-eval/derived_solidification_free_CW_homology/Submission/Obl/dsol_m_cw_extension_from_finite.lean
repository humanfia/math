import Mathlib
import ChallengeDeps
import Submission.Obl.dsol_m_cw_extension_from_finite.Comparison
import Submission.Obl.dsol_m_cw_extension_from_finite.Continuity
set_option linter.unusedVariables false

/-!
# `Submission.dsol_m_cw_extension_from_finite`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.dsol_m_cw_extension_from_finite`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/dsol_m_cw_extension_from_finite/`
belong to this obligation.
-/

theorem Submission.dsol_m_cw_extension_from_finite : ∀ (D : CategoryTheory.Functor LightCondensed.Solid.DLightCondAb LightCondensed.Solid.DSolid) (_adjD : CategoryTheory.Adjunction D LightCondensed.Solid.derivedInclusion), ∀ (a : CategoryTheory.NatTrans LightCondensed.Solid.singularChainsLightCondAbCWDerivedFunctor (CategoryTheory.Functor.comp LightCondensed.Solid.CWTopCat.toTopCat (CategoryTheory.Functor.comp LightCondensed.Solid.freeLightCondAbOfTopFunctor (CategoryTheory.Functor.comp (DerivedCategory.singleFunctor LightCondAb 0) (CategoryTheory.Functor.comp D LightCondensed.Solid.derivedInclusion))))), (∀ (X : LightCondensed.Solid.CWTopCat) [c : Topology.CWComplex (Set.univ : Set X.obj)] [Topology.CWComplex.Finite (Set.univ : Set X.obj)], CategoryTheory.IsIso (a.app X)) → ∀ X : LightCondensed.Solid.CWTopCat, CategoryTheory.IsIso (a.app X) := by
  intro D adj a ha X
  exact Submission.Obl.dsol_m_cw_extension_from_finite.extension_of_homology_continuity
    D (Submission.Obl.dsol_m_cw_extension_from_finite.solidifiedSingleHomology_preservesFilteredColimits
      D adj) a ha X
