-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ClosedSubsetCohomology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedCohomology
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedSupport
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304TestTopology.CanonicalConstants

/-! Ambient and homeomorphism comparisons for constant sheaf cohomology. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

variable {X Y : TopCat.{0}}

/-- The closed-support model `L Z` computes cohomology on the actual
closed subspace, rather than on a different carrier. -/
def closedSubsetCohomologyIso (Z : Set X) (hZ : IsClosed Z) (q : ℤ) :
    (H q X).obj (L Z) ≅
      (H q (TopCat.of Z)).obj (locallyConstantModuleSheaf ℝ (TopCat.of Z)) :=
  closedPushCohomologyIso (incl Z) hZ.isClosedEmbedding_subtypeVal _ q

/-- The constant sheaf comparison under a homeomorphism uses the accepted
canonical coefficient map. -/
def homeoLocallyConstantSheafIso (e : X ≃ₜ Y) :
    locallyConstantModuleSheaf ℝ Y ≅
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.isoOfHomeo e).hom).obj
        (locallyConstantModuleSheaf ℝ X) := by
  letI := Submission.Lib.HS304TestTopology.constantModulePush_isIso_of_iso
    ℝ (ModuleCat.of ℝ ℝ) (TopCat.isoOfHomeo e)
  exact (constantSheafLocallyConstantIso ℝ Y).symm ≪≫
    asIso (Submission.Lib.HS304TestTopology.constantModulePush ℝ (ModuleCat.of ℝ ℝ)
      (TopCat.isoOfHomeo e).hom) ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.isoOfHomeo e).hom).mapIso
      (constantSheafLocallyConstantIso ℝ X)

/-- Actual constant-sheaf cohomology is invariant under homeomorphisms. -/
def locallyConstantCohomologyHomeoIso (e : X ≃ₜ Y) (q : ℤ) :
    (H q Y).obj (locallyConstantModuleSheaf ℝ Y) ≅
      (H q X).obj (locallyConstantModuleSheaf ℝ X) :=
  (H q Y).mapIso (homeoLocallyConstantSheafIso e) ≪≫
    closedPushCohomologyIso (TopCat.isoOfHomeo e).hom e.isClosedEmbedding _ q

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
