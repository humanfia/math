-- Adapted from o215/x1007, commit72a5091 (leaf commitda3b25f7), Submission/Obl/hs304_canonical_orbit_spectral_forms/NonexactCoreRigidity.lean.
import Submission.Obl.hs304_compact_character_class_covariance.SeedNonexactDerivedRigidity
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush
import Submission.Lib.HS304CharacterGeometry.Basic

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open scoped Classical Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance seedNonexactCoreRigidity1 (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance seedNonexactCoreRigidity2 (Z : TopCat.{0}) : (testObjects Z).IsTriangulated :=
  testObjects_triangulated Z
local instance seedNonexactCoreRigidity3 (Z : TestSpace) : T2Space Z.top :=
  Submission.Lib.HS304CharacterGeometry.testT2 Z
local instance seedNonexactCoreRigidity4 : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance
local instance seedNonexactCoreRigidity5 : CompactSpace TestSpace.point.top := by
  change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  exact isCompact_iff_compactSpace.mp isCompact_singleton

/-- The lowest-degree scalar comparison on every shifted native constant
line. No acyclicity or ordinary direct-image exactness is assumed. -/
theorem corePush_naturalEnd_single_scalar {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) [PreconnectedSpace X.top] (f : X.top ⟶ Y.top)
    (n : ℤ)
    (A : TestCategory X.top)
    (eA : (testInclusion X.top).obj A ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X.top) n).obj (realConstant X.top))
    (θ : testInclusion X.top ⋙ derivedPush f ⟶ testInclusion X.top ⋙ derivedPush f) :
    ∃ c : ℝ, ∀ (V : RealSheaf Y.top)
      (g : (DerivedCategory.Plus.singleFunctor (RealSheaf Y.top) n).obj V ⟶
        (derivedPush f).obj ((testInclusion X.top).obj A)),
      g ≫ θ.app A = c • g := by
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf X.top) n
  let Q := T.pointObject⟦-n⟧
  let eQ : (testInclusion TestSpace.point.top).obj Q ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf TestSpace.point.top) n).obj
        (realConstant TestSpace.point.top) :=
    ((testInclusion TestSpace.point.top).commShiftIso (-n)).app T.pointObject ≪≫
      (shiftFunctor _ (-n)).mapIso T.pointObjectIso ≪≫
      Submission.Obl.hs304_local_dual_stalk_costalk_zero.shiftedConstantSingleIso
        TestSpace.point.top n
  let P (x : X.top) : TestCategory X.top :=
    (T.push TestSpace.point X (ContinuousMap.const TestSpace.point.top x)).functor.obj
      Q
  let eP (x : X.top) : (testInclusion X.top).obj (P x) ≅
      S.obj (skyscraperSheaf x (ModuleCat.of ℝ ℝ)) :=
    (T.underlyingPush TestSpace.point X (ContinuousMap.const TestSpace.point.top x)).app
        Q ≪≫
      (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top x))).mapIso
        eQ ≪≫
      Submission.Obl.hs304_local_dual_stalk_costalk_zero.singletonDerivedConstantPushIso
        TestSpace.point.top X.top ⟨0, rfl⟩ x n
  let E := (derivedPush f).mapIso
    (eA ≪≫ S.mapIso (constantSheafLocallyConstantIso ℝ X.top))
  obtain ⟨c, hc⟩ := nonexactDerivedPush_restricted_maps_scalar f n
    (testInclusion X.top) A (eA ≪≫ S.mapIso (constantSheafLocallyConstantIso ℝ X.top))
    P eP θ
  refine ⟨c, ?_⟩
  intro V g
  apply (cancel_mono E.hom).mp
  have h : (g ≫ E.hom) ≫ E.inv ≫ θ.app A ≫ E.hom = c • (g ≫ E.hom) :=
    hc V (g ≫ E.hom)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Linear.smul_comp] using h

/-- The degree-zero specialization on Geometry's actual native core. -/
theorem corePush_naturalEnd_heart_scalar {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) [PreconnectedSpace X.top] (f : X.top ⟶ Y.top)
    (A : TestCategory X.top)
    (eA : (testInclusion X.top).obj A ≅ realConstantComplex X.top)
    (θ : testInclusion X.top ⋙ derivedPush f ⟶ testInclusion X.top ⋙ derivedPush f) :
    ∃ c : ℝ, ∀ (V : RealSheaf Y.top)
      (g : (DerivedCategory.Plus.singleFunctor (RealSheaf Y.top) 0).obj V ⟶
        (derivedPush f).obj ((testInclusion X.top).obj A)),
      g ≫ θ.app A = c • g :=
  corePush_naturalEnd_single_scalar T X Y f 0 A eA θ

/-- Every commutator with a natural comparison defect vanishes after maps
from degree-zero sheaves, even when higher direct images occur. -/
theorem corePush_naturalEnd_heart_commutes {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) [PreconnectedSpace X.top] (f : X.top ⟶ Y.top)
    (A : TestCategory X.top)
    (eA : (testInclusion X.top).obj A ≅ realConstantComplex X.top)
    (θ : testInclusion X.top ⋙ derivedPush f ⟶ testInclusion X.top ⋙ derivedPush f)
    (u : End ((derivedPush f).obj ((testInclusion X.top).obj A)))
    (V : RealSheaf Y.top)
    (g : (DerivedCategory.Plus.singleFunctor (RealSheaf Y.top) 0).obj V ⟶
      (derivedPush f).obj ((testInclusion X.top).obj A)) :
    g ≫ θ.app A ≫ u = g ≫ u ≫ θ.app A := by
  obtain ⟨c, hc⟩ := corePush_naturalEnd_heart_scalar T X Y f A eA θ
  rw [← Category.assoc, hc V g, ← Category.assoc, hc V (g ≫ u), Linear.smul_comp]

end
end Submission.Obl.hs304_compact_character_class_covariance
