-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/SphereTopLine.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.TwoPointCover

/-! The actual top cohomology line of every positive-dimensional sphere. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

local instance sphereLineCompact (n : ℕ) : CompactSpace (sphereTop n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Hemisphere.E (n + 1)) 1)

/-- The circle's top cohomology line, normalized by the difference of the
actual two equatorial section values in the closed-hemisphere cover. -/
def circleTopCohomologyIso :
    (H 1 (sphereTop 1)).obj (locallyConstantModuleSheaf ℝ (sphereTop 1)) ≅
      ModuleCat.of ℝ ℝ :=
  (sphereUnionCohomologyIso 1 1).symm ≪≫
    twoPointCoverH1Iso (Hemisphere.cap_isClosed 1 true) (Hemisphere.cap_isClosed 1 false)
      (Hemisphere.cap_preconnected 1 true) (Hemisphere.cap_preconnected 1 false)
      (Hemisphere.circleEquatorPoint true) (Hemisphere.circleEquatorPoint false)
      Hemisphere.circleEquatorPoint_ne Hemisphere.circleEquator_cases
      (hemisphere_cohomology_isZero 1 true 1 (by norm_num))
      (hemisphere_cohomology_isZero 1 false 1 (by norm_num))

/-- The actual top cohomology of S^(n+1) is a real line, obtained by the
actual successive suspension connecting maps from the circle line. -/
def sphereTopCohomologyIso (n : ℕ) :
    (H (n + 1) (sphereTop (n + 1))).obj
        (locallyConstantModuleSheaf ℝ (sphereTop (n + 1))) ≅ ModuleCat.of ℝ ℝ := by
  induction n with
  | zero => exact circleTopCohomologyIso
  | succ n ih =>
    have e := sphereSuspensionCohomologyIso (n + 1) (n + 1) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using e.symm ≪≫ ih

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
