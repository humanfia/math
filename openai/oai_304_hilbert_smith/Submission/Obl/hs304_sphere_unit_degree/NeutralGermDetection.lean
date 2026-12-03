import Submission.Obl.hs304_sphere_unit_degree.IntegralDegree
import Submission.Obl.hs304_sphere_unit_degree.ContractiblePush
import Submission.Obl.hs304_sphere_unit_degree.NeutralDetection
import Submission.Obl.hs304_open_support_localization_kernel

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304CharacterGeometry Submission.Lib.HS304LocalInterfaces

noncomputable section

local instance neutralGermDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance neutralGermTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance neutralGermSupportTriangulated (X : TestSpace) (U : Opens X.top) :
    (nativeSupport X U).IsTriangulated := nativeSupport_isTriangulated X U
local instance neutralGermLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The literal specialization of neutral-form reduction to the native
Verdier projection. It concerns actual neutral forms, before taking the
target Witt quotient. -/
def NativeNeutralReduction {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) : Prop :=
  ∀ A : (T.duality X).Form,
    ((nativeProjection T X U).toDualityFunctor.mapForm A).IsNeutral →
    ∃ K : (T.duality X).Form,
      IsZero ((nativeProjection T X U).functor.obj K.obj) ∧
      wittClass (T.duality X) K = wittClass (T.duality X) A

/-- The actual supported-form image equality for the specified open inclusion. -/
def NativeSupportedWittImage {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) : Prop :=
  (T.wittPush (openSpace X U) X (openSpaceInclusion X U)).range =
    AddSubgroup.closure {x : WittGroup (T.duality X) |
      ∃ A : (T.duality X).Form, nativeSupport X U A.obj ∧ wittClass (T.duality X) A = x}

theorem native_supported_class_eq_zero {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (X : TestSpace) (U : Opens X.top) [ContractibleSpace U]
    (hI : NativeSupportedWittImage T X U)
    (A : (T.duality X).Form) (hA : nativeSupport X U A.obj) :
    wittClass (T.duality X) A = 0 := by
  have hmem : wittClass (T.duality X) A ∈
      (T.wittPush (openSpace X U) X (openSpaceInclusion X U)).range := by
    rw [hI]
    exact AddSubgroup.subset_closure ⟨A, hA, rfl⟩
  obtain ⟨x, hx⟩ := hmem
  letI : ContractibleSpace (openSpace X U).top := (inferInstance : ContractibleSpace U)
  exact hx.symm.trans (DFunLike.congr_fun
    (wittPush_contractible_eq_zero T hpoint (openSpace X U) X (openSpaceInclusion X U)) x)

/-- Reduction to a killed form and the supported-image equality kill every
source form with neutral native image. Accepted object-kernel detection
identifies the killed object's literal compact support in the open. -/
theorem native_neutral_detection_of_reduction {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (X : TestSpace) (U : Opens X.top) [ContractibleSpace U]
    (hR : NativeNeutralReduction T X U) (hI : NativeSupportedWittImage T X U)
    (A : (T.duality X).Form)
    (hA : ((nativeProjection T X U).toDualityFunctor.mapForm A).IsNeutral) :
    wittClass (T.duality X) A = 0 := by
  obtain ⟨K, hK, hKA⟩ := hR A hA
  have hsupp : nativeSupport X U K.obj :=
    (Submission.hs304_open_support_localization_kernel X (openSpace X U)
      (openSpaceInclusion X U) (openSpaceInclusion_open X U)
      (nativeSupport X U).trW.Localization (nativeProjection T X U).functor
      (nativeProjection T X U).additive (nativeProjection_isLocalization T X U) K.obj).1 hK
  exact hKA.symm.trans (native_supported_class_eq_zero T hpoint X U hI K hsupp)

/-- Actual isometric germs suffice: apply neutral reduction only to their
difference form, whose localized lagrangian is the split diagonal. -/
theorem wittClass_eq_of_germ_isometry_of_neutral_reduction {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point)) (hG : GermLocalization T)
    (X : TestSpace) [CompactSpace X.top] (U : Opens X.top) [ContractibleSpace U]
    (hR : NativeNeutralReduction T X U) (hI : NativeSupportedWittImage T X U)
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
  exact wittClass_eq_of_map_isometry_of_neutral_detection (nativeProjection T X U)
    (native_neutral_detection_of_reduction T hpoint X U hR hI) A B e

/-- The integral sphere degree law follows from neutral-form reduction
and the supported-image equality, using only the accepted germ calculus
and object-kernel theorem. Full Witt exactness is unnecessary here. -/
theorem sphere_unit_degree_of_nativeNeutralReduction {j : ℕ} (T : Geometry j)
    (hpoint : Subsingleton (testWittGroup T TestSpace.point))
    (hR : ∀ (X : TestSpace) (U : Opens X.top), NativeNeutralReduction T X U)
    (hI : ∀ (X : TestSpace) (U : Opens X.top), NativeSupportedWittImage T X U)
    (f : C(Sphere (2 * j + 3), Sphere (2 * j + 3))) :
    spherePush T f (sphereUnit T) =
      Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T := by
  apply sphere_unit_degree_of_splitting_and_detection T
    (localTheory_clopenOrthogonalSplitting T.localTheory) _ f
  apply punctureFormDetection_of_contractible_germ_detection T
  intro X hX U _hne hc N k hk hcov A B a
  letI : ContractibleSpace U := hc
  exact wittClass_eq_of_germ_isometry_of_neutral_reduction T hpoint
    (Submission.hs304_compact_source_germ_calculus j T) X U (hR X U) (hI X U)
    N k hk hcov A B a

end

end Submission.Obl.hs304_sphere_unit_degree
