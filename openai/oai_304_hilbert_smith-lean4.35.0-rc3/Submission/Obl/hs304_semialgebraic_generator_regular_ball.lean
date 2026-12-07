import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_semialgebraic_generator_regular_ball.ChartBall
import Submission.Obl.hs304_semialgebraic_generator_regular_ball.Boundedness
import Submission.Obl.hs304_semialgebraic_generator_regular_ball.FiniteConstant
import Submission.Obl.hs304_semialgebraic_generator_regular_ball.Reduction
import Submission.Lib.HS304SimplicialFibreGeometry.FiniteRealCohomology
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product
import Submission.Obl.hs304_product_open_direct_image_cohomology
set_option linter.unusedVariables false

/-!
# `Submission.hs304_semialgebraic_generator_regular_ball`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_semialgebraic_generator_regular_ball`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_semialgebraic_generator_regular_ball/`
belong to this obligation.
-/

theorem Submission.hs304_semialgebraic_generator_regular_ball : ∀ (d : ℕ), match Submission.Lib.HS304SheafWitt.TestSpace.sphere d with | X => ∀ A : Submission.Lib.HS304SheafWitt.Ambient X.top, Submission.Lib.HS304SphereWittInputs.semialgebraicGenerators d A → ∀ V : Set X.top, IsOpen V → V.Nonempty → ∃ (center : EuclideanSpace ℝ (Fin d)) (radius : ℝ) (_hr : 0 < radius), match Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen d ⟨Metric.ball center radius, Metric.isOpen_ball⟩ with | U => ∃ (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i), Set.range i ⊆ V ∧ ((∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → CategoryTheory.Limits.IsZero ((Submission.Lib.HS304SheafWitt.openSheafRestriction i hi).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A r))) ∧ ∀ r : ℤ, ∃ V : FGModuleCat.{0} ℝ, Nonempty (((Submission.Lib.HS304SheafWitt.openSheafRestriction i hi).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A r)) ≅ (CategoryTheory.constantSheaf (Opens.grothendieckTopology U.top) (ModuleCat.{0} ℝ)).obj ((CategoryTheory.forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V))) := by
  apply Submission.Obl.hs304_semialgebraic_generator_regular_ball.regularBallIn_of_map_degreewise_generic
  intro d N K hK f hgraph r V hV
  obtain ⟨W, hWV, hW, m, L, e, he⟩ :=
    Submission.hs304_semialgebraic_generic_simplicial_product d N K hK f hgraph V hV
  obtain ⟨comparison⟩ :=
    Submission.hs304_product_open_direct_image_cohomology d N K hK f W m L e he r
  by_cases hr : 0 ≤ r
  · let H : ModuleCat.{0} ℝ :=
      (Submission.Lib.HS304Transgression.CupProduct.cochainComplex ℝ
        (TopCat.toSSet.obj (TopCat.of
          ↥(Submission.Lib.HS304SimplicialLocalProducts.realization L)))).homology r.toNat
    have : Module.Finite ℝ H :=
      Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve.finite_realization_real_cochain_homology
        L r.toNat
    refine ⟨W, hWV, hW, FGModuleCat.of ℝ H, ⟨?_⟩⟩
    convert comparison using 1
    simp only [ite_eq_left hr]
    rfl
  · refine ⟨W, hWV, hW, FGModuleCat.of ℝ (Fin 0 → ℝ), ⟨?_⟩⟩
    convert comparison using 1
    simp only [ite_eq_right hr]
    rfl
