import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.SimplexFrozen
set_option linter.unusedVariables false

/-!
# `Submission.hs304_simplex_dual_semialgebraic_image`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_simplex_dual_semialgebraic_image/`
belong to this obligation.
-/

theorem Submission.hs304_simplex_dual_semialgebraic_image : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) [_inst : ∀ X : TopCat.{0}, CategoryTheory.ObjectProperty.IsTriangulated (Submission.Lib.HS304SheafWitt.testObjects X)], (∀ (n : ℕ) (i : ContinuousMap ↥{x : (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top | x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top), (∀ x, i x = x.val) → (CategoryTheory.ObjectProperty.triangEnvelope (fun A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top => A = Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top ∨ A = (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom i)).obj (Submission.Lib.HS304SheafWitt.realConstantComplex (TopCat.of ↥{x : (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top | x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1})))) ((Submission.Lib.HS304SheafWitt.testInclusion (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top).obj ((T.duality (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n)).obj (T.ballObject n)))) → ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (_hK : Set.Finite K.faces) (s : Finset (Fin N → ℝ)) (_hs : s ∈ K.faces) (_hmax : ∀ t ∈ K.faces, t ⊆ s) (X : Submission.Lib.HS304SheafWitt.TestSpace) (e : X.top ≃ₜ ↥K.space) (f : ContinuousMap ↥K.space (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top) (_hf : Submission.Lib.HS304SphereWittInputs.PolynomialSet (Fin N ⊕ Fin ((2 * j + 3) + 1)) (Submission.Lib.HS304SphereWittInputs.sphereGraph K f)) (Q : Submission.Lib.HS304SheafWitt.TestCategory X.top) (_hQ : Nonempty (CategoryTheory.Iso ((Submission.Lib.HS304SheafWitt.testInclusion X.top).obj Q) (Submission.Lib.HS304SheafWitt.realConstantComplex X.top))), Submission.Lib.HS304SphereWittInputs.semialgebraicObjects (2 * j + 3) ((Submission.Lib.HS304SheafWitt.testInclusion (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top).obj ((T.push X (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)) (ContinuousMap.comp f (e : ContinuousMap X.top ↥K.space))).functor.obj ((T.duality X).obj Q))) := by
  exact Submission.Obl.hs304_simplex_dual_semialgebraic_image.simplex_frozen_statement
