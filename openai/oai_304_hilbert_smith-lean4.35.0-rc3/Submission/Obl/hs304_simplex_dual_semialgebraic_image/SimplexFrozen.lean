-- Adapted from o172, session x0629, commits d164f8c through 04079a3,
-- Submission/Obl/hs304_semialgebraic_sphere_duality/SimplexFrozen.lean. All proofs written in this workspace.
import Submission.Obl.hs304_simplex_dual_semialgebraic_image.SimplexSource

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_simplex_dual_semialgebraic_image

open CategoryTheory
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

noncomputable section

local instance simplexFrozenDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

/-- The already constructed simplex proof has exactly the frozen conditional
simplex type introduced by o172's decomposition. -/
theorem simplex_frozen_statement : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) [_inst : ∀ X : TopCat.{0}, CategoryTheory.ObjectProperty.IsTriangulated (Submission.Lib.HS304SheafWitt.testObjects X)], (∀ (n : ℕ) (i : ContinuousMap ↥{x : (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top | x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top), (∀ x, i x = x.val) → (CategoryTheory.ObjectProperty.triangEnvelope (fun A : Submission.Lib.HS304SheafWitt.Ambient (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top => A = Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top ∨ A = (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom i)).obj (Submission.Lib.HS304SheafWitt.realConstantComplex (TopCat.of ↥{x : (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top | x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1})))) ((Submission.Lib.HS304SheafWitt.testInclusion (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top).obj ((T.duality (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n)).obj (T.ballObject n)))) → ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (_hK : Set.Finite K.faces) (s : Finset (Fin N → ℝ)) (_hs : s ∈ K.faces) (_hmax : ∀ t ∈ K.faces, t ⊆ s) (X : Submission.Lib.HS304SheafWitt.TestSpace) (e : X.top ≃ₜ ↥K.space) (f : ContinuousMap ↥K.space (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top) (_hf : Submission.Lib.HS304SphereWittInputs.PolynomialSet (Fin N ⊕ Fin ((2 * j + 3) + 1)) (Submission.Lib.HS304SphereWittInputs.sphereGraph K f)) (Q : Submission.Lib.HS304SheafWitt.TestCategory X.top) (_hQ : Nonempty (CategoryTheory.Iso ((Submission.Lib.HS304SheafWitt.testInclusion X.top).obj Q) (Submission.Lib.HS304SheafWitt.realConstantComplex X.top))), Submission.Lib.HS304SphereWittInputs.semialgebraicObjects (2 * j + 3) ((Submission.Lib.HS304SheafWitt.testInclusion (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top).obj ((T.push X (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)) (ContinuousMap.comp f (e : ContinuousMap X.top ↥K.space))).functor.obj ((T.duality X).obj Q))) := by
  intro j T inst hball N K hK s hs hmax X e f hf Q hQ
  letI := inst
  apply simplex_source_semialgebraic T ?_ N K hK ⟨s, hs, hmax⟩ X e Q hQ f hf
  intro n
  have hn := hball n (ballBoundaryInclusion n) (fun _ => rfl)
  change (ObjectProperty.triangEnvelope (fun A : Ambient (TestSpace.closedBall n).top =>
    A = realConstantComplex (TestSpace.closedBall n).top ∨ A = ballBoundaryComplex n))
      ((T.duality (TestSpace.closedBall n)).obj (T.ballObject n)).obj at hn
  have he : (fun A : Ambient (TestSpace.closedBall n).top =>
      A = realConstantComplex (TestSpace.closedBall n).top ∨ A = ballBoundaryComplex n) =
      (ObjectProperty.singleton (realConstantComplex (TestSpace.closedBall n).top) ⊔
        ObjectProperty.singleton (ballBoundaryComplex n)) := by
    ext A
    simp only [ObjectProperty.prop_sup_iff, ObjectProperty.singleton_iff, eq_comm]
  simpa only [ballEnvelope, he] using hn

end
end Submission.Obl.hs304_simplex_dual_semialgebraic_image
