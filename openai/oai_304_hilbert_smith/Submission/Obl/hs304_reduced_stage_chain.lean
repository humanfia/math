import Mathlib
import ChallengeDeps
import Submission.Lib.HS304PoleRowInputs
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_hemisphere_two_region_base
import Submission.Obl.hs304_reduced_stage_chain.StageStep
import Submission.Obl.hs304_reduced_stage_chain.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.hs304_reduced_stage_chain`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_reduced_stage_chain`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_reduced_stage_chain/`
belong to this obligation.
-/

theorem Submission.hs304_reduced_stage_chain : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T → Submission.Lib.HS304SphereWittInputs.GermLocalization T → Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T → Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → Submission.Lib.HS304PoleRowInputs.NativeOpenCoverCofinality → Submission.Lib.HS304PoleRowInputs.LocalizationRows → Submission.Lib.HS304PoleRowInputs.RegionContraction T → ∃ E : ℕ → Submission.Lib.HS304CharacterLattice.Comparison.{1}, Submission.Lib.HS304FiniteAlgebra.HasExponentBound (E 0).map 1 ∧ (Submission.Lib.HS304PoleRowInputs.DenseDoubling → Nonempty (∀ n : ℕ, n < 2 * j + 3 → Submission.Lib.HS304CharacterLattice.DenseSquare (E n) (E (n + 1)))) ∧ ∃ (a : (E (2 * j + 3)).source ≃+ Submission.Lib.HS304SphereWittInputs.SemialgebraicWittGroup T) (b : (E (2 * j + 3)).target ≃+ Submission.Lib.HS304SheafWitt.sphereGroup T), ∀ x, Submission.Lib.HS304SphereWittInputs.semialgebraicComparison T (a x) = b ((E (2 * j + 3)).map x) := by
  intro j T hT hGerm hOpen hPoint cofinality rows hRC
  exact Submission.Obl.hs304_reduced_stage_chain.stage_chain T hPoint
    (Submission.hs304_hemisphere_two_region_base j T hT hGerm hOpen hPoint cofinality rows hRC)
    (fun doubling k hk => Submission.Obl.hs304_reduced_stage_chain.fixedReducedStage_step
      T hT rows cofinality hRC doubling k hk)
