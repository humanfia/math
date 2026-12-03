-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/EuclideanBallCompact.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.BallCompactCohomology
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.CompactCohomologyHomeomorph
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Actual compact-support cohomology for every Euclidean open ball. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Metric
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

local instance euclideanBallChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

/-- The compact ambient model's open interior is the actual Euclidean open ball. -/
def ballInteriorHomeomorph (n : ℕ) :
    TopCat.of (ballInteriorOpen n) ≃ₜ TopCat.of (Metric.ball (0 : Hemisphere.E n) 1) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, ball_subset_closedBall y.property⟩, y.property⟩
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Positive rescaling and translation give the literal arbitrary-radius open ball. -/
def euclideanBallHomeomorph (n : ℕ) (c : Hemisphere.E n) (r : ℝ) (hr : 0 < r) :
    TopCat.of (Metric.ball (0 : Hemisphere.E n) 1) ≃ₜ TopCat.of (Metric.ball c r) :=
  (OpenPartialHomeomorph.unitBallBall c r hr).toHomeomorphSourceTarget

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- Actual compact-support cohomology of every positive-radius Euclidean
open n-ball has one real line in degree n. -/
def euclideanBallCompactTopIso (n : ℕ) (c : Hemisphere.E n) (r : ℝ) (hr : 0 < r) :
    constantCompactCohomology (TopCat.of (Metric.ball c r)) n ≅ ModuleCat.of ℝ ℝ :=
  compactConstantCohomologyHomeoIso
      ((ballInteriorHomeomorph n).trans (euclideanBallHomeomorph n c r hr)) n ≪≫
    ballCompactTopIso n

/-- The same actual cohomology is zero in every other integer degree. -/
theorem euclideanBallCompactCohomology_isZero (n : ℕ) (c : Hemisphere.E n) (r : ℝ) (hr : 0 < r)
    (q : ℤ) (hqn : q ≠ (n : ℤ)) :
    IsZero (constantCompactCohomology (TopCat.of (Metric.ball c r)) q) :=
  (ballCompactCohomology_isZero n q hqn).of_iso
    (compactConstantCohomologyHomeoIso
      ((ballInteriorHomeomorph n).trans (euclideanBallHomeomorph n c r hr)) q)

/-- The same computation on the whole Euclidean space, through its actual
homeomorphism to the open unit ball. -/
def euclideanCompactTopIso (n : ℕ) :
    constantCompactCohomology (TopCat.of (Hemisphere.E n)) n ≅ ModuleCat.of ℝ ℝ :=
  compactConstantCohomologyHomeoIso
      ((ballInteriorHomeomorph n).trans Homeomorph.unitBall.symm) n ≪≫ ballCompactTopIso n

theorem euclideanCompactCohomology_isZero (n : ℕ) (q : ℤ) (hqn : q ≠ (n : ℤ)) :
    IsZero (constantCompactCohomology (TopCat.of (Hemisphere.E n)) q) :=
  (ballCompactCohomology_isZero n q hqn).of_iso
    (compactConstantCohomologyHomeoIso
      ((ballInteriorHomeomorph n).trans Homeomorph.unitBall.symm) q)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
