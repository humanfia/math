import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_relative_dress_fiber_model.ModelRows
import Submission.Obl.hs304_relative_dress_fiber_model.ModelVerticalRows

open Submission.Obl.hs304_relative_dress_fiber_model
set_option linter.unusedVariables false

/-!
# `Submission.hs304_relative_dress_fiber_model`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_relative_dress_fiber_model`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_relative_dress_fiber_model/`
belong to this obligation.
-/

theorem Submission.hs304_relative_dress_fiber_model : ∀ (E B : Type) [TopologicalSpace E] [TopologicalSpace B] (p : ContinuousMap E B) (b : B), SimplyConnectedSpace B → PathConnectedSpace ({e : E // p e = b}) → (∀ (Z : Type) [TopologicalSpace Z] (g : ContinuousMap Z E) (H : ContinuousMap (↥unitInterval × Z) B), (∀ z : Z, p (g z) = H (0, z)) → ∃ L : ContinuousMap (↥unitInterval × Z) E, (∀ z : Z, L (0, z) = g z) ∧ ∀ (t : ↥unitInterval) (z : Z), p (L (t, z)) = H (t, z)) → (∀ q : ℕ, CategoryTheory.IsIso (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom p))) → ∀ n : ℕ, 0 < n → (∀ k : ℕ, 0 < k → k < n → Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (k)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of ({e : E // p e = b})))) → ∃ K : HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ), (∀ s t : ℕ, Subsingleton (((HomologicalComplex₂.flip K).X (t)).homology (s))) ∧ (∀ s t : ℕ, t < n → Subsingleton ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (t)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology (s))) ∧ Nonempty (CategoryTheory.Iso ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (n)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology (1)) (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (n)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of ({e : E // p e = b})))) := by
  intro E B _ _ p b hB hF hp hH n hn hLower
  letI : SimplyConnectedSpace B := hB
  letI : PathConnectedSpace (Fiber p b) := hF
  refine ⟨DressModel.relativeDress ℚ p, ?_, ?_, ?_⟩
  · exact DressModel.relativeDress_horizontal_rows ℚ p hH
  · exact relativeDress_lower_e2_subsingleton ℚ p hp b n hLower
  · exact ⟨relativeDress_fiber_edge ℚ p hp b n hn⟩
