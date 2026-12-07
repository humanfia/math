-- Adapted from this LOT tree, o225/x0815, commit 2c8b71c;
-- Submission/Obl/hs304_euclidean_origin_costalk/Homeomorphism.lean.
import Submission.Obl.hs304_local_point_normalization.Interface
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Obl.hs304_compact_form_lift.SheafEmbedding

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_point_normalization.CostalkTransport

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

/-- Compute the literal full-open origin costalk on the coordinate vector space. -/
def originCostalkCoordinateEquiv (n : ℕ) (r : ℤ) :
    (originSkyscraper n ⟶ (realConstantComplex (euclid n).top)⟦r⟧) ≃ₗ[ℝ]
      pointCostalkHom (TopCat.of (Fin n → ℝ)) 0 r := by
  let e : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) ≃ₜ (Fin n → ℝ) :=
    (Homeomorph.Set.univ _).trans (PiLp.homeomorph 2 (fun _ : Fin n => ℝ))
  exact pointCostalkHomeomorphEquiv
    (X := TopCat.of ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))))
    (Y := TopCat.of (Fin n → ℝ)) e ⟨0, Set.mem_univ _⟩ r

end
end Submission.Obl.hs304_local_point_normalization.CostalkTransport
