-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/CylinderSupport.lean. Existing attributions below are retained.
import Submission.Obl.hs304_supported_global_region_contraction.CenteredCylinderFunctor
import Submission.Obl.hs304_compact_character_class_covariance.PullbackStalks
import Submission.Obl.hs304_open_core_image_duality.Ambient
import Submission.Obl.hs304_compact_source_germ_calculus.Support
import Submission.Obl.hs304_contractible_open_witt_surjectivity.PointSupport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_supported_global_region_contraction

open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304PoleRowInputs
open Submission.Lib.HS304DerivedSheaves Submission.Lib.HS304CompactSourceFunctors
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

local instance cylinderSupportDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance cylinderSupportTest (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

local instance cylinderSupportModuleDerived : HasDerivedCategory (ModuleCat.{0} ℝ) :=
  HasDerivedCategory.standard _

/-- Actual inverse image pulls every cohomology-stalk support bound back. -/
theorem supportedIn_derivedPullback {X Y : TopCat.{0}} (f : X ⟶ Y)
    (A : Ambient Y) (S : Set Y) (hA : SupportedIn Y A S) :
    SupportedIn X ((derivedPullback (R := ℝ) f).obj A) (f ⁻¹' S) := by
  intro x hx r
  exact IsZero.of_iso (hA (f x) hx r)
    ((Submission.Obl.hs304_compact_character_class_covariance.derivedPullbackCohomologyStalkIso
      f x r).app A)

/-- A compact support bound has compact image under any actual direct image. -/
theorem compactSupportIn_derivedPush {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    (f : X ⟶ Y) (A : Ambient X) (K : Set X) (hK : IsCompact K)
    (hA : SupportedIn X A K) (W : Set Y) (hf : f '' K ⊆ W) :
    CompactSupportIn W ((derivedPush f).obj A) := by
  exact ⟨f '' K, hK.image f.hom.continuous, hf,
    Submission.Obl.hs304_open_core_image_duality.pushforward_cohomology_supported
      (K := ℝ) f A K hK hA⟩

/-- The full sphere-cylinder lagrangian remains compactly supported in any
region preserved by the given homotopy. -/
theorem compactSupportIn_sphereCylinder {n : ℕ}
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (W : Set (TestSpace.sphere n).top)
    (hH : ∀ z, z.2 ∈ W → H z ∈ W)
    (A : Ambient (TestSpace.sphere n).top) (hA : CompactSupportIn W A) :
    CompactSupportIn W
      ((derivedPush (TopCat.ofHom H)).obj
        ((derivedPullback (R := ℝ)
          (intervalProductProjection (TestSpace.sphere n).top)).obj A)) := by
  letI : T2Space (TestSpace.sphere n).top :=
    Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
  obtain ⟨K, hK, hKW, hA⟩ := hA
  let S : Set (unitInterval × (TestSpace.sphere n).top) := Set.univ ×ˢ K
  have hS : IsCompact S := isCompact_univ.prod hK
  have he : (intervalProductProjection (TestSpace.sphere n).top) ⁻¹' K = S := by
    ext z
    simp [S, intervalProductProjection]
  have hsupp := supportedIn_derivedPullback
    (intervalProductProjection (TestSpace.sphere n).top) A K hA
  rw [he] at hsupp
  apply compactSupportIn_derivedPush (TopCat.ofHom H) _ S hS hsupp
  rintro _ ⟨z, hz, rfl⟩
  exact hH z (hKW hz.2)

/-- If the last slice is constant on the input support region, its direct
image is compactly supported at precisely the designated point. -/
theorem compactSupportIn_endpoint {n : ℕ}
    (f : C((TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (W : Set (TestSpace.sphere n).top) (p : (TestSpace.sphere n).top)
    (hf : ∀ x ∈ W, f x = p)
    (A : Ambient (TestSpace.sphere n).top) (hA : CompactSupportIn W A) :
    CompactSupportIn {p} ((derivedPush (TopCat.ofHom f)).obj A) := by
  letI : T2Space (TestSpace.sphere n).top :=
    Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
  obtain ⟨K, hK, hKW, hA⟩ := hA
  apply compactSupportIn_derivedPush (TopCat.ofHom f) A K hK hA
  rintro _ ⟨x, hx, rfl⟩
  exact hf x (hKW hx)

/-- The endpoint object is the actual point image of an actual test object.
The point reconstruction is imported from accepted o186. -/
theorem sphere_endpoint_point_image {n : ℕ}
    (f : C((TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (W : Set (TestSpace.sphere n).top) (p : (TestSpace.sphere n).top)
    (hf : ∀ x ∈ W, f x = p)
    (A : TestCategory (TestSpace.sphere n).top) (hA : CompactSupportIn W A.obj) :
    ∃ V : TestCategory TestSpace.point.top,
      Nonempty ((derivedPush (TopCat.ofHom f)).obj A.obj ≅
        (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).obj V.obj) := by
  let B := (testPush (TopCat.ofHom f)).obj A
  let I := testPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))
  let q := Submission.Obl.hs304_contractible_open_witt_surjectivity.pointProjection
    (TestSpace.sphere n)
  let P := testPush (TopCat.ofHom q)
  let eB : B.obj ≅ (derivedPush (TopCat.ofHom f)).obj A.obj :=
    (Submission.Lib.HS304CompactSourceFunctors.testPushUnderlying (TopCat.ofHom f)).app A
  obtain ⟨K, hK, hKp, hBp⟩ := compactSupportIn_endpoint f W p hf A.obj hA
  have hB : SupportedIn (TestSpace.sphere n).top B.obj {p} :=
    (SupportedIn.mono hBp hKp).of_iso eB.symm
  let e : I.obj (P.obj B) ≅ B :=
    Submission.Obl.hs304_contractible_open_witt_surjectivity.pointSupportedCoreIso
      (TestSpace.sphere n) p I P (Submission.Lib.HS304CompactSourceFunctors.testPushUnderlying _)
      (Submission.Lib.HS304CompactSourceFunctors.testPushUnderlying _)
      B (fun x hx => hB x (by simpa only [Set.mem_singleton_iff] using hx))
  exact ⟨P.obj B, ⟨eB.symm ≪≫ (testInclusion _).mapIso e.symm ≪≫
    (Submission.Lib.HS304CompactSourceFunctors.testPushUnderlying _).app (P.obj B)⟩⟩

end
end Submission.Obl.hs304_supported_global_region_contraction
