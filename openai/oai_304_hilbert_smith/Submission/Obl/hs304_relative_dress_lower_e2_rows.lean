import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_relative_dress_lower_e2_rows.Presentation
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-!
# `Submission.hs304_relative_dress_lower_e2_rows`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_relative_dress_lower_e2_rows`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_relative_dress_lower_e2_rows/`
belong to this obligation.
-/

theorem Submission.hs304_relative_dress_lower_e2_rows : ∀ (R : Type) [Ring R] (E B : Type) [TopologicalSpace E] [TopologicalSpace B] (p : ContinuousMap E B) (b : B) (V : CategoryTheory.SimplicialObject TopCat.{0}) (ε : CategoryTheory.NatTrans V ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (TopCat.of B))) (e : ∀ a : SimplexCategoryᵒᵖ, Homeomorph (V.obj a) ({u : ContinuousMap (SimplexCategory.toTop₀.obj (Opposite.unop a)) E // ∀ x y, p (u x) = p (u y)})), (∀ (a c : SimplexCategoryᵒᵖ) (f : Quiver.Hom a c) (x : V.obj a), (e c (V.map f x)).val = (e a x).val.comp (SimplexCategory.toTop₀.map f.unop).hom) → (∀ (a : SimplexCategoryᵒᵖ) (x : V.obj a) (y : SimplexCategory.toTop₀.obj (Opposite.unop a)), ε.app a x = p ((e a x).val y)) → PathConnectedSpace B → PathConnectedSpace ({e : E // p e = b}) → (∀ (Z : Type) [TopologicalSpace Z] (g : ContinuousMap Z E) (H : ContinuousMap (↥unitInterval × Z) B), (∀ z : Z, p (g z) = H (0, z)) → ∃ L : ContinuousMap (↥unitInterval × Z) E, (∀ z : Z, L (0, z) = g z) ∧ ∀ (t : ↥unitInterval) (z : Z), p (L (t, z)) = H (t, z)) → ∀ n : ℕ, 0 < n → (∀ k : ℕ, 0 < k → k < n → Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} R) (k)).obj (ModuleCat.of R R)).obj (TopCat.of ({e : E // p e = b})))) → ∀ s t : ℕ, t < n → Subsingleton ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) (t)).mapHomologicalComplex (ComplexShape.down ℕ)).obj (HomologicalComplex.homotopyCofiber ((HomologicalComplex₂.flipFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)).map ((AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} R) ℕ)).map (CategoryTheory.Functor.whiskerRight ε ((AlgebraicTopology.singularChainComplexFunctor.{0, 0, 1} (ModuleCat.{0} R)).obj (ModuleCat.of R R))))))).homology (s)) := by
  intro R _ E B _ _ p b V ε e he hε hB hF hp n hn hvan s t ht
  letI := hB
  letI := hF
  let i := Submission.Obl.hs304_relative_dress_lower_e2_rows.presentationConeIso
    p V e he R ε hε
  let H := (HomologicalComplex.homologyFunctor (ModuleCat.{0} R)
    (ComplexShape.down ℕ) t).mapHomologicalComplex (ComplexShape.down ℕ)
  apply ModuleCat.isZero_iff_subsingleton.mp
  exact (Submission.Obl.hs304_relative_dress_lower_e2_rows.relativeDress_lower_e2_vanish
    R p hp b n (fun k hk hkn => ModuleCat.isZero_iff_subsingleton.mpr (hvan k hk hkn))
    s t ht).of_iso
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) s).mapIso
        (H.mapIso i))
