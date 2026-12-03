-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/BasicDegrees.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/BasicDegrees.lean.
import Mathlib
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Lib.HS304SheafCharacters.GodementInjectives
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.PointPush
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.InjectiveDetection
import Submission.Obl.hs304_connected_constant_endomorphisms.Scalar
import Submission.Obl.hs304_verdier_sphere_line.ConstantNonzero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_local_dual_stalk_costalk_zero
open scoped Classical

noncomputable section

local instance basicDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance basicAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

abbrev euclideanTest (n : ℕ) : TestSpace := TestSpace.euclideanOpen n ⊤

def euclideanOrigin (n : ℕ) : (euclideanTest n).top := ⟨0, Set.mem_univ _⟩

def originMap (n : ℕ) : TestSpace.point.top ⟶ (euclideanTest n).top :=
  TopCat.ofHom (ContinuousMap.const TestSpace.point.top (euclideanOrigin n))

abbrev originSource (n : ℕ) : Ambient (euclideanTest n).top :=
  (derivedPush (originMap n)).obj (realConstantComplex TestSpace.point.top)

abbrev originCostalk (n : ℕ) (r : ℤ) :=
  originSource n ⟶ (realConstantComplex (euclideanTest n).top)⟦r⟧

/-- The source in the frozen costalk is the actual degree-zero skyscraper. -/
def originSourceIso (n : ℕ) :
    originSource n ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (euclideanTest n).top) 0).obj
        ((skyscraperSheafFunctor (euclideanOrigin n)).obj (ModuleCat.of ℝ ℝ)) := by
  refine (derivedPush (originMap n)).mapIso
    ((shiftFunctorZero (Ambient TestSpace.point.top) ℤ).app
      (realConstantComplex TestSpace.point.top)).symm ≪≫ ?_
  simpa only [neg_zero, originMap] using
    pointDerivedConstantSkyscraperIso (euclideanTest n) (euclideanOrigin n) 0

/-- There are no negative extensions between degree-zero sheaves. -/
theorem originCostalk_negative (n : ℕ) (r : ℤ) (hr : r < 0) :
    Subsingleton (originCostalk n r) := by
  let S := ((skyscraperSheafFunctor (euclideanOrigin n)).obj (ModuleCat.of ℝ ℝ))
  let e := shiftedConstantSingleIso (euclideanTest n).top (-r)
  have he : (realConstantComplex (euclideanTest n).top)⟦r⟧ ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (euclideanTest n).top) (-r)).obj
        (realConstant (euclideanTest n).top) := by simpa using e
  have hz : Subsingleton
      ((DerivedCategory.Plus.singleFunctor (RealSheaf (euclideanTest n).top) 0).obj S ⟶
        (DerivedCategory.Plus.singleFunctor (RealSheaf (euclideanTest n).top) (-r)).obj
          (realConstant (euclideanTest n).top)) :=
    subsingleton_of_forall_eq 0 (fun f =>
      (DerivedCategory.Plus.TStructure.t (C := RealSheaf (euclideanTest n).top)).zero
        f 0 (-r) (by omega))
  exact (Iso.homCongr (originSourceIso n) he).subsingleton

local instance basicZeroEuclideanSubsingleton : Subsingleton (euclideanTest 0).top := by
  change Subsingleton ↥(⊤ : Opens (EuclideanSpace ℝ (Fin 0)))
  infer_instance

local instance basicZeroEuclideanConnected : ConnectedSpace (euclideanTest 0).top :=
  { toPreconnectedSpace := inferInstance
    toNonempty := ⟨euclideanOrigin 0⟩ }

local instance basicPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

/-- In dimension zero, the literal origin map is a homeomorphism of one-point spaces. -/
def zeroOriginIso : TestSpace.point.top ≅ (euclideanTest 0).top where
  hom := originMap 0
  inv := TopCat.ofHom (ContinuousMap.const (euclideanTest 0).top
    (⟨0, rfl⟩ : TestSpace.point.top))
  hom_inv_id := by ext; exact Subsingleton.elim _ _
  inv_hom_id := by ext; exact Subsingleton.elim _ _

/-- The dimension-zero source is canonically the target constant complex. -/
def zeroOriginSourceIso : originSource 0 ≅ realConstantComplex (euclideanTest 0).top := by
  haveI : IsIso (canonicalConstantPush (originMap 0)) :=
    Submission.Lib.HS304CompactSourceFunctors.canonicalConstantPush_isIso_of_iso zeroOriginIso
  exact (asIso (canonicalConstantPush (originMap 0))).symm

/-- Endomorphisms of an actual nonempty connected constant complex form the real line. -/
def constantEndomorphismEquiv (X : TopCat.{0}) [ConnectedSpace X] (x : X) :
    (realConstantComplex X ⟶ realConstantComplex X) ≃ₗ[ℝ] ℝ := by
  let f := LinearMap.toSpanSingleton ℝ
    (realConstantComplex X ⟶ realConstantComplex X) (𝟙 (realConstantComplex X))
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_toSpanSingleton ℝ
      (Submission.Obl.hs304_verdier_sphere_line.realConstantComplex_id_ne_zero X x))
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨c, hc⟩ :=
      Submission.Obl.hs304_connected_constant_endomorphisms.realConstantComplex_endomorphisms X g
    exact ⟨c, hc.symm⟩
  exact (LinearEquiv.ofBijective f ⟨hi, hs⟩).symm

/-- Every costalk degree except zero vanishes in dimension zero. -/
theorem originCostalk_zeroDim_vanishing (r : ℤ) (hr : r ≠ 0) :
    Subsingleton (originCostalk 0 r) := by
  let S := ((skyscraperSheafFunctor (euclideanOrigin 0)).obj (ModuleCat.of ℝ ℝ))
  let A := (DerivedCategory.Plus.singleFunctor (RealSheaf (euclideanTest 0).top) 0).obj S
  let e : realConstantComplex (euclideanTest 0).top ≅ A :=
    zeroOriginSourceIso.symm ≪≫ originSourceIso 0
  let t : (realConstantComplex (euclideanTest 0).top)⟦r⟧ ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf (euclideanTest 0).top) (-r)).obj S :=
    (shiftFunctor _ r).mapIso e ≪≫
      ((DerivedCategory.Plus.singleFunctors (RealSheaf (euclideanTest 0).top)).shiftIso
        r (-r) 0 (by omega)).app S
  have : Injective S :=
    Submission.Lib.HS304SheafCharacters.skyscraperSheaf_injective (euclideanOrigin 0) _
  have hzero : IsZero ((DerivedCategory.Plus.homologyFunctor
      (RealSheaf (euclideanTest 0).top) (-r)).obj A) := by
    rcases lt_or_gt_of_ne (show -r ≠ 0 by omega) with h | h
    · exact DerivedCategory.Plus.isZero_homology_of_isGE A 0 (-r) h
    · exact DerivedCategory.Plus.isZero_homology_of_isLE A 0 (-r) h
  have := plus_to_single_subsingleton_of_homology_zero A (-r) S hzero
  exact (Iso.homCongr (originSourceIso 0) t).subsingleton

/-- The real line in dimension zero, with the fixed ambient linear structures. -/
def originCostalk_zeroDim_line : originCostalk 0 0 ≃ₗ[ℝ] ℝ :=
  (Linear.homCongr ℝ zeroOriginSourceIso
    ((shiftFunctorZero (Ambient (euclideanTest 0).top) ℤ).app _)).trans
      (constantEndomorphismEquiv (euclideanTest 0).top (euclideanOrigin 0))

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
