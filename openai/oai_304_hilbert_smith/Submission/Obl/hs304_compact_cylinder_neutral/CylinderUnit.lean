import Submission.Obl.hs304_compact_cylinder_neutral.ProperUnitTransport
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderUnitReduction
import Submission.Obl.hs304_compact_cylinder_neutral.PrismSquare

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304TestTopology Submission.Lib.HS304CompactSourceFunctors
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance cylinderUnitDerived (Y : TopCat.{0}) : HasDerivedCategory (RealSheaf Y) :=
  derivedChoice Y

local instance cylinderUnitPointSubsingleton : Subsingleton TestSpace.point.top := by
  change Subsingleton ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  infer_instance

local instance cylinderUnitCylinderAdditive (X Z : TestSpace)
    (e : unitInterval × X.top ≃ₜ Z.top) : (ambientCylinder X Z e).Additive := by
  dsimp [ambientCylinder]
  infer_instance

local instance cylinderUnitPushAdditive {Y Z : TopCat.{0}} (f : Y ⟶ Z) :
    (derivedPush f).Additive := by
  dsimp [derivedPush, derivedPushforward]
  infer_instance

/-- The literal interval product is the cartesian base change of the
interval map to a point. -/
theorem intervalProjection_isPullback (Y : TopCat.{0})
    (q : TopCat.of unitInterval ⟶ TestSpace.point.top) (r : Y ⟶ TestSpace.point.top) :
    IsPullback (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(unitInterval × Y, unitInterval)))
      (intervalProjection Y) q r := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · ext x
    exact Subsingleton.elim _ _
  · apply PullbackCone.isLimitAux'
    intro S
    let l : S.pt ⟶ TopCat.of (unitInterval × Y) :=
      TopCat.ofHom ⟨fun x => (S.fst x, S.snd x), by fun_prop⟩
    refine ⟨l, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · intro m h₁ h₂
      ext x
      exact Prod.ext (ConcreteCategory.congr_hom h₁ x) (ConcreteCategory.congr_hom h₂ x)

/-- A scalar interval unit gives the actual projection unit on constant
objects over every compact Hausdorff base. -/
theorem intervalProjection_constant_unit_isIso (Y : TopCat.{0}) [T2Space Y] [CompactSpace Y]
    (q : TopCat.of unitInterval ⟶ TestSpace.point.top)
    [IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) q).unit.app
      (realConstantComplex TestSpace.point.top))] :
    IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) (intervalProjection Y)).unit.app
      (realConstantComplex Y)) := by
  let r : Y ⟶ TestSpace.point.top :=
    TopCat.ofHom ⟨fun _ => ⟨0, Set.mem_singleton 0⟩, continuous_const⟩
  let u : TopCat.of (unitInterval × Y) ⟶ TopCat.of unitInterval :=
    TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let sq := intervalProjection_isPullback Y q r
  letI : T2Space TestSpace.point.top := testSpace_t2 TestSpace.point
  have hq : IsProperMap q := q.hom.continuous.isProperMap
  have hp : IsProperMap (intervalProjection Y) :=
    (intervalProjection Y).hom.continuous.isProperMap
  have hη : IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) (intervalProjection Y)).unit.app
      ((derivedPullback r).obj (realConstantComplex TestSpace.point.top))) :=
    properBaseChange_unit_isIso_on_pull q (intervalProjection Y) u r sq.w.symm
      hq.isClosedMap (fun _ => hq.isCompact_preimage isCompact_singleton)
      hp.isClosedMap (fun _ => hp.isCompact_preimage isCompact_singleton)
      (pullbackSquare_fiber_isInducing sq) (pullbackSquare_fiber_range sq) _
  exact (NatTrans.isIso_app_iff_of_iso
    (derivedPullbackPushforwardAdjunction (R := ℝ) (intervalProjection Y)).unit
    (derivedConstantPullbackIso r)).mp hη

/-- Scalar interval invariance extends to the actual projection unit on
the entire fixed compact-source thick category. -/
theorem cylinder_unit_isIso_of_scalar
    (q : TopCat.of unitInterval ⟶ TestSpace.point.top)
    [IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) q).unit.app
      (realConstantComplex TestSpace.point.top))]
    (X Z : TestSpace) (e : unitInterval × X.top ≃ₜ Z.top) (A : TestCategory X.top) :
    IsIso ((ambientCylinderAdjunction X Z e).unit.app A.obj) := by
  apply cylinder_unit_isIso_of_generators X Z e
  intro B hB
  rcases hB with rfl | ⟨N, K, hK, f, ⟨v⟩⟩
  · have h₁ := isZero_zero (Ambient X.top)
    have h₂ := ((ambientCylinder X Z e) ⋙ derivedPush
      (TopCat.ofHom (cylinderProjection e))).map_isZero h₁
    exact h₁.isIso h₂ _
  · let Y := TopCat.of ↥K.space
    letI : CompactSpace Y := isCompact_iff_compactSpace.mp (polyhedron_isCompact N K hK)
    letI : T2Space X.top := testSpace_t2 X
    letI : T2Space Z.top := testSpace_t2 Z
    let g := cylinderPrismMap e (TopCat.ofHom f)
    let sq := cylinderPrism_isPullback e (TopCat.ofHom f)
    have hf : IsProperMap (TopCat.ofHom f) := f.continuous.isProperMap
    have hg : IsProperMap g := cylinderPrismMap_isProper e (TopCat.ofHom f)
    have : IsIso ((derivedPullbackPushforwardAdjunction (R := ℝ) (intervalProjection Y)).unit.app
        (realConstantComplex Y)) := intervalProjection_constant_unit_isIso Y q
    have hη : IsIso ((ambientCylinderAdjunction X Z e).unit.app
        ((derivedPush (TopCat.ofHom f)).obj (realConstantComplex Y))) :=
      properBaseChange_unit_isIso_on_push (TopCat.ofHom f) g (intervalProjection Y)
        (TopCat.ofHom (cylinderProjection e)) sq.w.symm
        hf.isClosedMap (fun _ => hf.isCompact_preimage isCompact_singleton)
        hg.isClosedMap (fun _ => hg.isCompact_preimage isCompact_singleton)
        (pullbackSquare_fiber_isInducing sq) (pullbackSquare_fiber_range sq) _
    exact (NatTrans.isIso_app_iff_of_iso (ambientCylinderAdjunction X Z e).unit v).mpr hη

end
end Submission.Obl.hs304_compact_cylinder_neutral
