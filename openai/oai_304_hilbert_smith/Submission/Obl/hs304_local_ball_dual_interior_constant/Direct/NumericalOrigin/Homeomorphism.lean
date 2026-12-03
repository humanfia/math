-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/Homeomorphism.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/Homeomorphism.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.BasicDegrees
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear
import Submission.Obl.hs304_compact_form_lift.SheafEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance homeoDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance homeoAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance homeoPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Additive := by dsimp [derivedPush]; infer_instance
local instance homeoPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).CommShift ℤ := by dsimp [derivedPush]; infer_instance
local instance homeoPushLinear {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedPush f).Linear ℝ :=
  Submission.Lib.HS304CompactSourceFunctors.derivedPush_linear f

abbrev pointCostalkHom (X : TopCat.{0}) (z : X) (r : ℤ) :=
  (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top z))).obj
    (realConstantComplex TestSpace.point.top) ⟶ (realConstantComplex X)⟦r⟧

/-- The actual point costalk Hom modules are invariant under homeomorphisms. -/
def pointCostalkHomeomorphEquiv {X Y : TopCat.{0}} (e : X ≃ₜ Y) (z : X) (r : ℤ) :
    pointCostalkHom X z r ≃ₗ[ℝ] pointCostalkHom Y (e z) r := by
  let f : X ⟶ Y := (TopCat.isoOfHomeo e).hom
  let i : TestSpace.point.top ⟶ X :=
    TopCat.ofHom (ContinuousMap.const TestSpace.point.top z)
  let j : TestSpace.point.top ⟶ Y :=
    TopCat.ofHom (ContinuousMap.const TestSpace.point.top (e z))
  let F := derivedPush f
  let hF := Submission.Obl.hs304_compact_form_lift.derivedPushFullyFaithful f e.isInducing
  let h : pointCostalkHom X z r ≃ₗ[ℝ]
      (F.obj ((derivedPush i).obj (realConstantComplex TestSpace.point.top)) ⟶
        F.obj ((realConstantComplex X)⟦r⟧)) :=
    LinearEquiv.ofBijective (F.mapLinearMap ℝ) hF.homEquiv.bijective
  have hij : i ≫ f = j := by ext; rfl
  let a : F.obj ((derivedPush i).obj (realConstantComplex TestSpace.point.top)) ≅
      (derivedPush j).obj (realConstantComplex TestSpace.point.top) :=
    ((Submission.Lib.HS304DerivedSheaves.derivedPushforwardCompIso ℝ i f).app
      (realConstantComplex TestSpace.point.top)).symm ≪≫
        eqToIso (congrArg (fun g => (derivedPush g).obj
          (realConstantComplex TestSpace.point.top)) hij)
  haveI : IsIso (canonicalConstantPush f) :=
    Submission.Lib.HS304CompactSourceFunctors.canonicalConstantPush_isIso_of_iso
      (TopCat.isoOfHomeo e)
  let b : F.obj ((realConstantComplex X)⟦r⟧) ≅ (realConstantComplex Y)⟦r⟧ :=
    (F.commShiftIso r).app _ ≪≫
      (shiftFunctor (Ambient Y) r).mapIso (asIso (canonicalConstantPush f)).symm
  exact h.trans (Linear.homCongr ℝ a b)

/-- Remove the literal full-open subtype in the frozen Euclidean model. -/
def euclideanCostalkFullEquiv (n : ℕ) (r : ℤ) :
    originCostalk n r ≃ₗ[ℝ]
      pointCostalkHom (TopCat.of (EuclideanSpace ℝ (Fin n))) 0 r := by
  change pointCostalkHom (TopCat.of ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    ⟨0, Set.mem_univ _⟩ r ≃ₗ[ℝ]
      pointCostalkHom (TopCat.of (EuclideanSpace ℝ (Fin n))) 0 r
  exact pointCostalkHomeomorphEquiv
    (X := TopCat.of ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    (Y := TopCat.of (EuclideanSpace ℝ (Fin n)))
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin n))) ⟨0, Set.mem_univ _⟩ r

/-- The same comparison to the coordinate vector space used in the support induction. -/
def euclideanCostalkCoordinateEquiv (n : ℕ) (r : ℤ) :
    originCostalk n r ≃ₗ[ℝ] pointCostalkHom (TopCat.of (Fin n → ℝ)) 0 r :=
  euclideanCostalkFullEquiv n r ≪≫ₗ
    pointCostalkHomeomorphEquiv
      (X := TopCat.of (EuclideanSpace ℝ (Fin n))) (Y := TopCat.of (Fin n → ℝ))
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph 0 r

end
end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin
