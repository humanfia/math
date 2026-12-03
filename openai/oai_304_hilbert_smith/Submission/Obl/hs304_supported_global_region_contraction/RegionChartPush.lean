-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/RegionChartPush.lean. Existing attributions below are retained.
-- Adapted from this LOT tree, o242/x1196, Submission/Obl/hs304_translated_pole_localization_data/RegionChartPush.lean.
-- Existing attribution follows; source-model APIs are imported from accepted o241.
-- Generalized from this LOT tree, o242/x1074 PoleChartPush.lean (3834baac),
-- itself adapted from o194/x0978 337be569. The open region is now arbitrary.
import Submission.Obl.hs304_supported_global_region_contraction.RegionChartObjects
import Submission.Lib.HS304DerivedSheaves.SheafComposition
import Submission.Lib.HS304CompactSourceFunctors.CanonicalConstants
import Submission.Obl.hs304_verdier_core_stability.ClosedUnion

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_supported_global_region_contraction.Region

open TopologicalSpace
open Submission.Obl.hs304_native_cover_cofinality
open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304DerivedSheaves
open scoped ZeroObject

noncomputable section

variable {n : ℕ} (W : Opens (TestSpace.sphere n).top)

local instance regionChartPushDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance regionChartPushSemiNonempty  : (semialgebraicGenerators n).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance regionChartPushSemiTriangulated  : (semialgebraicObjects n).IsTriangulated := by
  dsimp [semialgebraicObjects]
  infer_instance
local instance regionChartPushSemiRetracts  : (semialgebraicObjects n).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]
  infer_instance

def regionInclusionTop  : TopCat.of (W) ⟶ (TestSpace.sphere n).top :=
  TopCat.ofHom ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, (TestSpace.sphere n).top)))

def regionPush  :
    Ambient (TopCat.of (W)) ⥤ Ambient (TestSpace.sphere n).top :=
  derivedPush (regionInclusionTop W)

local instance regionChartPushAdditive  : (regionPush W).Additive := by
  dsimp [regionPush, derivedPush]
  infer_instance
local instance regionChartPushShift  : (regionPush W).CommShift ℤ := by
  dsimp [regionPush, derivedPush]
  infer_instance
local instance regionChartPushTriangulated  : (regionPush W).IsTriangulated := by
  dsimp [regionPush, derivedPush]
  infer_instance

/-- Literal graph generators of the actual chart give literal graph
generators of the sphere after the actual inclusion push. -/
theorem regionPush_preserves  :
    regionObjects W ≤ (semialgebraicObjects n).inverseImage (regionPush W) := by
  let P := (semialgebraicObjects n).inverseImage (regionPush W)
  have : P.IsTriangulated := by dsimp [P]; infer_instance
  have : P.IsStableUnderRetracts :=
    ⟨fun r hr => (semialgebraicObjects n).prop_of_retract (r.map (regionPush W)) hr⟩
  change (regionGenerators W).triangEnvelope ≤ P
  apply (ObjectProperty.triangEnvelope_le_iff _ (Q := P)).mpr
  intro A hA
  rcases hA with rfl | ⟨m, K, hK, g, hg, ⟨e⟩⟩
  · exact (semialgebraicObjects n).prop_of_isZero
      ((regionPush W).map_isZero (isZero_zero _))
  · let f : C(↥K.space, (TestSpace.sphere n).top) := ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, (TestSpace.sphere n).top))).comp g
    have hf : semialgebraicObjects n ((derivedPush (TopCat.ofHom f)).obj
        (realConstantComplex (TopCat.of ↥K.space))) :=
      (semialgebraicGenerators n).le_triangEnvelope _
        (Or.inr ⟨m, K, hK, f, hg, ⟨Iso.refl _⟩⟩)
    have hc : TopCat.ofHom g ≫ regionInclusionTop W = TopCat.ofHom f := by ext x; rfl
    let ψ : (regionPush W).obj A ≅ (derivedPush (TopCat.ofHom f)).obj
        (realConstantComplex (TopCat.of ↥K.space)) :=
      (regionPush W).mapIso e ≪≫
        (derivedPushforwardCompIso ℝ (TopCat.ofHom g) (regionInclusionTop W)).symm.app _ ≪≫
        eqToIso (congrArg (fun h => (derivedPush h).obj
          (realConstantComplex (TopCat.of ↥K.space))) hc)
    exact (semialgebraicObjects n).prop_of_iso ψ.symm hf

/-- A literal polynomial finite-source model recognizes a generator in
the actual pole-chart category, with the canonical coefficient-one iso. -/
theorem region_constant_image_of_model {m : ℕ} (X : TopCat.{0})
    (K : _root_.Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
    (e : ↥K.space ≃ₜ X) (g : C(X, W))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph K.space (fun x i => (g (e x)).val.val i))) :
    regionObjects W ((derivedPush (TopCat.ofHom g)).obj (realConstantComplex X)) := by
  apply (regionGenerators W).le_triangEnvelope
  refine Or.inr ⟨m, K, hK, g.comp (e : C(↥K.space, X)), hg, ⟨?_⟩⟩
  exact (Submission.Obl.hs304_verdier_core_stability.constantImageIsoOfIso
    (TopCat.ofHom g) (TopCat.isoOfHomeo e) (TopCat.ofHom (g.comp (e : C(↥K.space, X))))
    (by ext x; rfl)).symm

/-- Closed compact source cells with a literal polynomial graph give
actual chart objects, including cells with empty ambient interior. -/
theorem region_constant_image_of_halfspace {m : ℕ} (s : Set (Fin m → ℝ))
    (hs : Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.HasFiniteHalfspaces s)
    (hk : IsCompact s) (hne : s.Nonempty) (g : C(s, W))
    (hg : PolynomialSet (Fin m ⊕ Fin (n + 1))
      (coordinateGraph s (fun x i => (g x).val.val i))) :
    regionObjects W ((derivedPush (TopCat.ofHom g)).obj
      (realConstantComplex (TopCat.of s))) := by
  obtain ⟨ι, hι, a, c, h⟩ := hs
  letI : Fintype ι := hι
  obtain ⟨N, K, hK, e, u, hu, hpoly⟩ :=
    Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.finite_halfspace_model s a c h hk hne
  exact region_constant_image_of_model W (TopCat.of s) K hK e g
    (polynomialSet_coordinateGraph_parametrize K hK s
      (fun x i => (g x).val.val i) hg e u hu hpoly)

end

end Submission.Obl.hs304_supported_global_region_contraction.Region
