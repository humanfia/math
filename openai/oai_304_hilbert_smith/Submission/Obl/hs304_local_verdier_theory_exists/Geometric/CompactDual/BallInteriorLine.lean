-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/BallInteriorLine.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.ConstantOpenHomology
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.EuclideanDuality
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.BallStalks
import Submission.Lib.HS304TestTopology.OpenRestriction
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.CompactDual.Concentration
import Submission.Obl.hs304_semialgebraic_sphere_duality.OpenExtensionRecognition

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Dimension

noncomputable section

local instance ballInteriorLineChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

attribute [local instance] unitBallCompact

local instance ballInteriorLineLC (n : ℕ) :
    LocallyCompactSpace (TopCat.of (Dimension.ballInteriorOpen n)) :=
  (Dimension.ballInteriorOpen n).isOpen.locallyCompactSpace

variable [HasDerivedCategory (ModuleCat.{0} ℝ)]

/-- The surviving cohomology SHEAF of the actual native compact dual of
the literal constant closed-ball complex restricts to the literal constant
line on its actual open interior. No strong LocalTheory is assumed. -/
def rawDerivedRealBallConstantInteriorIso (n : ℕ) :
    (coefficientRestriction ℝ (Dimension.ballInteriorOpen n)).obj
        ((DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
          (rawDerivedCompactDual.obj (op (realConstantComplex (unitBallTop n))))) ≅
      realConstant (TopCat.of (Dimension.ballInteriorOpen n)) := by
  let X := TopCat.of (Dimension.ballInteriorOpen n)
  let iB : X ⟶ unitBallTop n := openInclusion (Dimension.ballInteriorOpen n)
  let hiB := openInclusion_isOpenEmbedding (Dimension.ballInteriorOpen n)
  let iE : X ⟶ euclideanTop n :=
    (TopCat.isoOfHomeo (ballInteriorHomeomorph n)).hom ≫
      openInclusion (euclideanBallOpen n 0 1)
  have hiE : IsOpenEmbedding iE :=
    (openInclusion_isOpenEmbedding (euclideanBallOpen n 0 1)).comp
      (ballInteriorHomeomorph n).isOpenEmbedding
  let eB := rawDerivedRealConstantOpenHomologyIso iB hiB (-(n : ℤ))
  let eE := rawDerivedRealConstantOpenHomologyIso iE hiE (-(n : ℤ))
  let eEuclidean :=
    (DerivedCategory.homologyFunctor (RealSheaf (euclideanTop n)) (-(n : ℤ))).mapIso
        (rawDerivedEuclideanRealConstantIso n) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (RealSheaf (euclideanTop n))
        (-(n : ℤ))).app (realConstant (euclideanTop n))
  exact eB ≪≫ eE.symm ≪≫
    (hiE.sheafPullback (ModuleCat.{0} ℝ)).mapIso eEuclidean ≪≫
    realConstantOpenSheafIso iE hiE

/-- The surviving actual cohomology sheaf is the actual extension by zero
of the interior constant line, reconstructed by the specified counit. -/
def rawDerivedRealBallConstantCohomologyExtensionIso (n : ℕ) :
    (DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
        (rawDerivedCompactDual.obj (op (realConstantComplex (unitBallTop n)))) ≅
      (openExtensionByZero ℝ (openInclusion (Dimension.ballInteriorOpen n))
        (openInclusion_isOpenEmbedding (Dimension.ballInteriorOpen n))).obj
          (realConstant (TopCat.of (Dimension.ballInteriorOpen n))) := by
  let F := (DerivedCategory.homologyFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
    (rawDerivedCompactDual.obj (op (realConstantComplex (unitBallTop n))))
  let i := openInclusion (Dimension.ballInteriorOpen n)
  let hi := openInclusion_isOpenEmbedding (Dimension.ballInteriorOpen n)
  have hzero (x : unitBallTop n) (hx : x ∉ Set.range i) :
      IsZero (sheafStalk (unitBallTop n) F x) := by
    have hxI : x ∉ Dimension.ballInteriorOpen n := by
      intro hxI
      exact hx ⟨⟨x, hxI⟩, rfl⟩
    have hxN : ¬‖x.val‖ < 1 := by
      simpa only [Dimension.ballInteriorOpen, Opens.mem_mk, Set.mem_preimage,
        Metric.mem_ball, dist_zero_right] using hxI
    have hxL : ‖x.val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    exact rawDerivedRealBallConstantBoundaryStalk_isZero n x
      (le_antisymm hxL (le_of_not_gt hxN)) (-(n : ℤ))
  haveI := Submission.Obl.hs304_semialgebraic_sphere_duality.openExtensionCounit_isIso
    ℝ i hi F hzero
  exact (asIso (Submission.Obl.hs304_semialgebraic_sphere_duality.openExtensionCounit
      ℝ i hi F)).symm ≪≫
    (openExtensionByZero ℝ i hi).mapIso (rawDerivedRealBallConstantInteriorIso n)

/-- The full actual native compact-dual object of the literal constant
closed n-ball is the interior constant extended by zero, in degree -n. -/
def rawDerivedRealBallConstantIso (n : ℕ) :
    rawDerivedCompactDual.obj (op (realConstantComplex (unitBallTop n))) ≅
      (DerivedCategory.singleFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).obj
        ((openExtensionByZero ℝ (openInclusion (Dimension.ballInteriorOpen n))
          (openInclusion_isOpenEmbedding (Dimension.ballInteriorOpen n))).obj
            (realConstant (TopCat.of (Dimension.ballInteriorOpen n)))) :=
  derivedConcentratedIsoSingle _ (-(n : ℤ))
      (fun r hr => rawDerivedRealBallConstantHomology_isZero n r hr) ≪≫
    (DerivedCategory.singleFunctor (RealSheaf (unitBallTop n)) (-(n : ℤ))).mapIso
      (rawDerivedRealBallConstantCohomologyExtensionIso n)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric
