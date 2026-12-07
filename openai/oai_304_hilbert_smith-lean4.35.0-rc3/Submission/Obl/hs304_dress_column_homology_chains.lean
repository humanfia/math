import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_dress_column_homology_chains.Columns
set_option linter.unusedVariables false

/-!
# `Submission.hs304_dress_column_homology_chains`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_dress_column_homology_chains`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_dress_column_homology_chains/`
belong to this obligation.
-/

theorem Submission.hs304_dress_column_homology_chains : ∀ (X B : TopCat.{0}) (x : X) (b : B) (f : ContinuousMap X B), f x = b → SimplyConnectedSpace X → ∀ (V : CategoryTheory.SimplicialObject TopCat.{0}) (e : ∀ n : Opposite SimplexCategory, V.obj n ≃ₜ {z : X × ContinuousMap (SimplexCategory.toTop.{0}.obj n.unop) {w : X × ContinuousMap unitInterval B // w.2 0 = f w.1 ∧ w.2 1 = b} // ∀ t, (z.2 t).val.1 = z.1}), (∀ (n m : Opposite SimplexCategory) (g : Quiver.Hom n m) (v : V.obj n), (e m ((V.map g) v)).val.1 = (e n v).val.1 ∧ (e m ((V.map g) v)).val.2 = ((e n v).val.2).comp (SimplexCategory.toTop.{0}.map g.unop).hom) → ∀ q : ℕ, Nonempty (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj (HomologicalComplex₂.flip ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ)).obj (CategoryTheory.Functor.comp V ((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ))))) ≅ (((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} ℤ)).obj (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Path b b)))).obj X)) := by
  intro X B x b f hx hX V e he q
  letI := hX
  exact ⟨Submission.Obl.hs304_dress_column_homology_chains.dressColumnHomologyIso
    X B x b f hx V e he q⟩
