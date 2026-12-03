-- Germ-detection scaffolding adapted from this LOT tree, o192 session x0862,
-- published commit be6d6d3, hs304_sphere_unit_degree/NeutralGermDetection.lean.
-- The split-surgery specialization removes its neutral-reduction premise.
import Submission.Obl.hs304_sphere_unit_degree.Surgery.SplitReduction
import Submission.Obl.hs304_sphere_unit_degree.SurgeryReduction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304LocalInterfaces

noncomputable section

local instance splitGermDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance splitGermTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance splitGermSupportTriangulated (X : TestSpace) (U : Opens X.top) :
    (nativeSupport X U).IsTriangulated := nativeSupport_isTriangulated X U
local instance splitGermLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance splitGermTestRealLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) :=
  testLinear X
local instance splitGermTestRationalLinear (X : TopCat.{0}) : Linear ℚ (TestCategory X) where
  homModule A B := Module.compHom (A ⟶ B) (algebraMap ℚ ℝ)
  smul_comp A B C r f g := by
    change ((r : ℝ) • f) ≫ g = (r : ℝ) • (f ≫ g)
    exact Linear.smul_comp _ _ _ _ _ _
  comp_smul A B C f r g := by
    change f ≫ ((r : ℝ) • g) = (r : ℝ) • (f ≫ g)
    exact Linear.comp_smul _ _ _ _ _ _

/-- A form killed by the native quotient is actually supported in the open;
the supported-image equality and contractibility then kill its class. -/
theorem native_killed_class_vanishes {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) [ContractibleSpace U]
    (hI : NativeSupportedWittImage T X U)
    (A : (T.duality X).Form)
    (hA : IsZero ((nativeProjection T X U).functor.obj A.obj)) :
    wittClass (T.duality X) A = 0 := by
  have hsupp : nativeSupport X U A.obj :=
    (Submission.hs304_open_support_localization_kernel X (openSpace X U)
      (openSpaceInclusion X U) (openSpaceInclusion_open X U)
      (nativeSupport X U).trW.Localization (nativeProjection T X U).functor
      (nativeProjection T X U).additive (nativeProjection_isLocalization T X U) A.obj).1 hA
  exact native_supported_class_eq_zero T (geometry_pointWitt_subsingleton T) X U hI A hsupp

/-- The concrete split surgery construction detects actual isometric germs.
Only the actual supported-image statement remains as an input. -/
theorem wittClass_eq_of_germ_isometry_of_split_surgery {j : ℕ} (T : Geometry j)
    (hG : GermLocalization T) (X : TestSpace) [CompactSpace X.top]
    (U : Opens X.top) [ContractibleSpace U] (hI : NativeSupportedWittImage T X U)
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hcov : (U : Set X.top)ᶜ ⊆ Set.range k)
    (A B : (T.duality X).Form)
    (a : ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm A)).Isometry
      ((T.localTheory.restrict X N k hk).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm B))) :
    wittClass (T.duality X) A = wittClass (T.duality X) B := by
  letI := nativeProjection_isLocalization T X U
  have hrange : Set.range (openSpaceInclusion X U) = (U : Set X.top) := Subtype.range_coe
  obtain ⟨e⟩ := germ_isometry T hG X (openSpace X U) (openSpaceInclusion X U)
    (openSpaceInclusion_open X U) N k hk (by rw [hrange]; exact hcov)
    (nativeProjection T X U).toDualityFunctor
    (Localization.inverts (nativeProjection T X U).functor _) A B a
  exact Surgery.wittClass_eq_of_map_isometry_of_killed_vanishing
    (nativeProjection T X U) (T.exact X) (nativeSupport X U).trW
    (native_killed_class_vanishes T X U hI) A B e

/-- Actual clopen splitting, germ roofs, split surgery and the point
calculation prove the integral degree law from the supported-image input. -/
theorem sphere_unit_degree_of_supportedFormImage {j : ℕ} (T : Geometry j)
    (hI : SupportedFormImage T)
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    spherePush T f (sphereUnit T) =
      Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T := by
  apply sphere_unit_degree_of_splitting_and_detection T
    (localTheory_clopenOrthogonalSplitting T.localTheory) _ f
  apply punctureFormDetection_of_contractible_germ_detection T
  intro X hX U _hne hc N k hk hcov A B a
  letI : ContractibleSpace U := hc
  exact wittClass_eq_of_germ_isometry_of_split_surgery T
    (Submission.hs304_compact_source_germ_calculus j T) X U
    (nativeSupportedWittImage_of_supportedFormImage T hI X U) N k hk hcov A B a

theorem unit_degree_torsion_of_supportedFormImage {j : ℕ} (T : Geometry j)
    (hI : SupportedFormImage T)
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    ∃ n : ℕ, 0 < n ∧ n • spherePush T f (sphereUnit T) =
      n • (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T) :=
  ⟨1, zero_lt_one, by simpa only [one_nsmul] using
    sphere_unit_degree_of_supportedFormImage T hI f⟩

end

end Submission.Obl.hs304_sphere_unit_degree
