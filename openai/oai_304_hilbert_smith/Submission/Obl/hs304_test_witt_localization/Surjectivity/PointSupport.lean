-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/PointSupport.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_open_core_image_duality.Ambient
import Submission.Obl.hs304_compact_form_lift.SheafEmbedding
import Submission.Lib.HS304CompactSourceFunctors.TestTopology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits Opposite Topology
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _
local instance (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
local instance : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance : CompactSpace TestSpace.point.top := by
  change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  exact isCompact_iff_compactSpace.mp isCompact_singleton

/-- The specified element of the fixed test point. -/
def pointOrigin : TestSpace.point.top := ⟨0, rfl⟩

/-- The actual point inclusion. -/
def pointInclusion (X : TestSpace) (b : X.top) : C(TestSpace.point.top, X.top) :=
  ContinuousMap.const _ b

/-- The actual projection to the fixed test point. -/
def pointProjection (X : TestSpace) : C(X.top, TestSpace.point.top) :=
  ContinuousMap.const _ pointOrigin

theorem pointInclusion_closed (X : TestSpace) (b : X.top) :
    IsClosedEmbedding (pointInclusion X b) :=
  (pointInclusion X b).continuous.isClosedEmbedding (fun _ _ _ => Subsingleton.elim _ _)

theorem pointProjection_comp_pointInclusion (X : TestSpace) (b : X.top) :
    (pointProjection X).comp (pointInclusion X b) = ContinuousMap.id _ := by
  ext
  exact Subsingleton.elim _ _

/-- A point-supported test object belongs to the ACTUAL point-pushforward
image. Its preimage is the actual global direct image, which is already a
test object; no compact-source descent through an arbitrary closed subset is used. -/
def pointSupportedCoreIso (X : TestSpace) (b : X.top)
    (I : TestCategory TestSpace.point.top ⥤ TestCategory X.top)
    (P : TestCategory X.top ⥤ TestCategory TestSpace.point.top)
    (hI : I ⋙ testInclusion X.top ≅
      testInclusion TestSpace.point.top ⋙ derivedPush (TopCat.ofHom (pointInclusion X b)))
    (hP : P ⋙ testInclusion TestSpace.point.top ≅
      testInclusion X.top ⋙ derivedPush (TopCat.ofHom (pointProjection X)))
    (A : TestCategory X.top)
    (hA : ∀ x : X.top, x ≠ b → ∀ n : ℤ,
      IsZero (sheafStalk X.top (cohomologySheaf X.top A.obj n) x)) :
    I.obj (P.obj A) ≅ A := by
  let i := TopCat.ofHom (pointInclusion X b)
  let r := TopCat.ofHom (pointProjection X)
  have hi : IsClosedEmbedding i := pointInclusion_closed X b
  have hir : i ≫ r = 𝟙 TestSpace.point.top := by
    ext
    exact Subsingleton.elim _ _
  haveI := AmbientSupport.ClosedSupport.derived_unit_isIso_of_cohomology_supported i hi A.obj
    (fun x hx n => hA x (fun hxb => hx ⟨pointOrigin, hxb.symm⟩) n)
  let B₀ := (derivedPullback (R := ℝ) i).obj A.obj
  let e₀ : (derivedPush i).obj B₀ ≅ A.obj :=
    (asIso ((derivedPullbackPushforwardAdjunction (R := ℝ) i).unit.app A.obj)).symm
  let c : derivedPush i ⋙ derivedPush r ≅ 𝟭 (Ambient TestSpace.point.top) :=
    (derivedPushforwardCompIso ℝ i r).symm ≪≫
      eqToIso (congrArg (fun f : TestSpace.point.top ⟶ TestSpace.point.top => derivedPush f) hir) ≪≫
      derivedPushforwardIdIso ℝ
  let eP : (testInclusion TestSpace.point.top).obj (P.obj A) ≅ B₀ :=
    hP.app A ≪≫ ((derivedPush r).mapIso e₀).symm ≪≫ c.app B₀
  let e : (testInclusion X.top).obj (I.obj (P.obj A)) ≅ A.obj :=
    hI.app (P.obj A) ≪≫ (derivedPush i).mapIso eP ≪≫ e₀
  exact ObjectProperty.isoMk (testObjects X.top) e

end
end Submission.Obl.hs304_test_witt_localization.Surjectivity
