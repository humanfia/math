import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_ball_basis_compact_cohomology.CylinderEndpoint
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereAssembly
import Submission.Obl.hs304_ball_basis_compact_cohomology.SphereFirstVanishing
set_option linter.unusedVariables false

/-!
# `Submission.hs304_ball_basis_compact_cohomology`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_ball_basis_compact_cohomology`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_ball_basis_compact_cohomology/`
belong to this obligation.
-/

theorem Submission.hs304_ball_basis_compact_cohomology : ∀ n:ℕ,match (fun U => ∃ (c:EuclideanSpace ℝ (Fin n)) (r:ℝ),0 < r ∧ Metric.closedBall c r ⊆ Metric.ball 0 1 ∧ (U:Set (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) = (Subtype.val:(Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top → EuclideanSpace ℝ (Fin n)) ⁻¹' Metric.ball c r:CategoryTheory.ObjectProperty (TopologicalSpace.Opens (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top)) with | P => match (CategoryTheory.Functor.comp ((CategoryTheory.Functor.comp (CategoryTheory.ObjectProperty.ι P) ((CategoryTheory.Functor.comp ((CategoryTheory.Functor.comp (CategoryTheory.yoneda) ((CategoryTheory.Functor.whiskeringRight (TopologicalSpace.Opens (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top)ᵒᵖ (Type 0) (ModuleCat.{0} ℝ)).obj (ModuleCat.free ℝ)))) (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) (ModuleCat.{0} ℝ)))))) (@DerivedCategory.Plus.singleFunctor (Submission.Lib.HS304SheafWitt.RealSheaf (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) _ _ (Submission.Lib.HS304SheafWitt.derivedChoice (Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top) 0)) with | J => Nonempty ((CategoryTheory.Functor.comp (J) (Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom ⟨fun _ => ⟨0,Set.mem_singleton 0⟩,continuous_const⟩:(Submission.Lib.HS304SheafWitt.TestSpace.closedBall n).top ⟶ Submission.Lib.HS304SheafWitt.TestSpace.point.top))) ≅ (CategoryTheory.Functor.const (CategoryTheory.ObjectProperty.FullSubcategory P)).obj ((Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top)⟦-(n:ℤ)⟧)) := by
  intro n
  change Nonempty
    (Submission.Obl.hs304_ball_basis_compact_cohomology.compactDiagram n ≅
      (CategoryTheory.Functor.const
        (Submission.Obl.hs304_ball_basis_compact_cohomology.Basis n)).obj
          (Submission.Obl.hs304_ball_basis_compact_cohomology.compactValue n))
  exact ⟨Submission.Obl.hs304_ball_basis_compact_cohomology.compactDiagramIsoOfCylinder
    Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder.sphereCylinder_endpoint_invariant n
      (Submission.Obl.hs304_ball_basis_compact_cohomology.compactInteriorValueIso n)⟩
