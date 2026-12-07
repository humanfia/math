-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/ClosedCohomology.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Basic
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.ClosedEmbeddingExact
import Submission.Lib.HS304DerivedSheaves.ExactDerived
import Submission.Lib.HS304DerivedSheaves.SheafComposition

/-! Cohomology of a closed subspace, computed through its actual direct image. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance closedCohomologyChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

variable {X Y : TopCat.{0}}

/-- A closed direct image in degree zero has the same actual derived
global sections as the original sheaf. -/
def closedPushRΓIso (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f) (F : RealSheaf X) :
    (RΓ Y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).obj F) ≅
      (RΓ X).obj F := by
  letI := closedEmbeddingPushforward_exact (K := ℝ) f hf
  let e := exactDerivedSingleIso (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f) 0 F
  exact (derivedPush (toPt Y)).mapIso e.symm ≪≫
    ((derivedPushforwardCompIso ℝ f (toPt Y)).app
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj F)).symm

/-- The resulting comparison on each ordinary cohomology module. -/
def closedPushCohomologyIso (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f)
    (F : RealSheaf X) (q : ℤ) :
    (H q Y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).obj F) ≅
      (H q X).obj F :=
  ptStalk.mapIso ((DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q).mapIso
    (closedPushRΓIso f hf F))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
