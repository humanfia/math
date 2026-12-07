import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_dress_row_homology_chains.Rows
set_option linter.unusedVariables false

/-!
# `Submission.hs304_dress_row_homology_chains`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_dress_row_homology_chains`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_dress_row_homology_chains/`
belong to this obligation.
-/

theorem Submission.hs304_dress_row_homology_chains : ∀ (E X : Type) [TopologicalSpace E] [TopologicalSpace X] (π : ContinuousMap E X) (V : CategoryTheory.SimplicialObject TopCat.{0}) (e : ∀ n : Opposite SimplexCategory, V.obj n ≃ₜ {z : X × ContinuousMap (SimplexCategory.toTop.{0}.obj n.unop) E // ∀ t, π (z.2 t) = z.1}), (∀ (n m : Opposite SimplexCategory) (g : Quiver.Hom n m) (v : V.obj n), (e m ((V.map g) v)).val.1 = (e n v).val.1 ∧ (e m ((V.map g) v)).val.2 = ((e n v).val.2).comp (SimplexCategory.toTop.{0}.map g.unop).hom) → ∀ q : ℕ, Nonempty (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj (CategoryTheory.Functor.comp V ((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)))) ≅ ChainComplex.alternatingConst.obj (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))) := by
  intro E X _ _ π V e he q
  exact ⟨Submission.Obl.hs304_dress_row_homology_chains.dressRowsHomologyIsoOfModel
    π V e he q⟩
