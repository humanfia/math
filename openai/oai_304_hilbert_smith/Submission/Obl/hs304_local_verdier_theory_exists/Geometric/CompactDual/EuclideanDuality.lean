-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/EuclideanDuality.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.EuclideanConstant
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.BallCorestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Dimension

noncomputable section

local instance euclideanDualityChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- Actual shrinking-ball corestrictions supply the entire local basis
input to the actual native Euclidean dual-object calculation. -/
theorem euclideanConstantCorestrictionsBasis_isIso (n : ℕ) :
    ∀ (x : TopCat.of (Hemisphere.E n)) (V : Opens (TopCat.of (Hemisphere.E n))),
      x ∈ V → ∃ U : Opens (TopCat.of (Hemisphere.E n)), x ∈ U ∧ U ≤ V ∧
        IsIso ((compactDerivedCohomologyDiagram
          (locallyConstantComplex (TopCat.of (Hemisphere.E n))) n).map
            (homOfLE (show U ≤ ⊤ from le_top))) := by
  intro x V hxV
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp V.isOpen x hxV
  refine ⟨euclideanBallOpen n x ε, Metric.mem_ball_self hε, hεV, ?_⟩
  exact euclideanBallCorestriction_to_top_isIso n (euclideanBallOpen n x ε)
    ⟨x, ε, hε, rfl⟩

/-- UNCONDITIONAL native compact dual of the actual locally constant
Euclidean coefficient complex, in every dimension including zero. -/
def rawDerivedEuclideanLocallyConstantIso (n : ℕ) :
    rawDerivedCompactDual.obj (op (locallyConstantComplex (TopCat.of (Hemisphere.E n)))) ≅
      (DerivedCategory.singleFunctor (RealSheaf (TopCat.of (Hemisphere.E n))) (-(n : ℤ))).obj
        (realConstant (TopCat.of (Hemisphere.E n))) :=
  rawDerivedEuclideanConstantSingleIso n (euclideanConstantCorestrictionsBasis_isIso n)

/-- UNCONDITIONAL native compact dual of the literal constant complex
used by the fixed geometric theory: the constant line in degree -n. -/
def rawDerivedEuclideanRealConstantIso (n : ℕ) :
    rawDerivedCompactDual.obj (op (realConstantComplex (TopCat.of (Hemisphere.E n)))) ≅
      (DerivedCategory.singleFunctor (RealSheaf (TopCat.of (Hemisphere.E n))) (-(n : ℤ))).obj
        (realConstant (TopCat.of (Hemisphere.E n))) :=
  rawDerivedEuclideanRealConstantSingleIso n (euclideanConstantCorestrictionsBasis_isIso n)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
