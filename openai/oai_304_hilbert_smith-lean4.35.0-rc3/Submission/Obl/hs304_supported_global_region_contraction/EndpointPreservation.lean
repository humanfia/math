-- Adapted from this LOT tree, o250 session x1221, commit dc79c2a434.
-- Source: Submission/Obl/hs304_translated_region_contraction/EndpointPreservation.lean. Existing attributions below are retained.
import Submission.Obl.hs304_supported_global_region_contraction.GlobalCylinderFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_supported_global_region_contraction

open CategoryTheory CategoryTheory.Limits Set
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304DerivedSheaves
open Submission.Obl.hs304_simplex_dual_semialgebraic_image
open scoped Submission.Lib.HS304DerivedSheaves ZeroObject

noncomputable section

local instance endpointDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance endpointSemiNonempty (n : ℕ) : (semialgebraicGenerators n).Nonempty :=
  ⟨0, Or.inl rfl⟩
local instance endpointSemiTriangulated (n : ℕ) : (semialgebraicObjects n).IsTriangulated := by
  dsimp [semialgebraicObjects]; infer_instance
local instance endpointSemiRetracts (n : ℕ) : (semialgebraicObjects n).IsStableUnderRetracts := by
  dsimp [semialgebraicObjects]; infer_instance
local instance endpointTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance endpointTestRetracts (X : TopCat.{0}) : (testObjects X).IsStableUnderRetracts := by
  dsimp [testObjects]; infer_instance

/-- Every constant image of an actual test object is semialgebraic on the
sphere. The source maps of generators disappear after this constant map. -/
theorem semialgebraic_constant_push {n : ℕ} (X : TopCat.{0})
    (p : (TestSpace.sphere n).top) (A : Ambient X) (hA : testObjects X A) :
    semialgebraicObjects n
      ((derivedPush (TopCat.ofHom (ContinuousMap.const X p))).obj A) := by
  let f : C(X, (TestSpace.sphere n).top) := ContinuousMap.const X p
  let F := derivedPush (TopCat.ofHom f)
  let P := (semialgebraicObjects n).inverseImage F
  letI : F.CommShift ℤ := by dsimp [F, derivedPush]; infer_instance
  letI : F.IsTriangulated := by dsimp [F, derivedPush]; infer_instance
  have : P.IsTriangulated := by dsimp [P]; infer_instance
  have : P.IsStableUnderRetracts :=
    ⟨fun r hr => (semialgebraicObjects n).prop_of_retract (r.map F) hr⟩
  have hle : testObjects X ≤ P := by
    change (generators X).triangEnvelope ≤ P
    apply (ObjectProperty.triangEnvelope_le_iff _ (Q := P)).mpr
    intro B hB
    rcases hB with rfl | ⟨m, K, hK, g, ⟨e⟩⟩
    · exact (semialgebraicObjects n).prop_of_isZero (F.map_isZero (isZero_zero _))
    · have hconst : semialgebraicObjects n
          ((derivedPush (TopCat.ofHom (f.comp g))).obj (realConstantComplex (TopCat.of ↥K.space))) :=
        (semialgebraicGenerators n).le_triangEnvelope _ (Or.inr
          ⟨m, K, hK, f.comp g, polynomialSet_coordinateGraph_const K.space
            (polynomialSet_polyhedron K hK) (fun i => p.val i), ⟨Iso.refl _⟩⟩)
      exact (semialgebraicObjects n).prop_of_iso
        ((F.mapIso e) ≪≫
          (derivedPushforwardCompIso ℝ (TopCat.ofHom g) (TopCat.ofHom f)).symm.app _).symm hconst
  exact hle A hA

/-- A terminal map constant on the support region preserves both literal
native categories and compact support in that region. -/
theorem native_endpoint_preserves {n : ℕ} (s : Bool)
    (f : C((TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (W : Set (TestSpace.sphere n).top) (p : (TestSpace.sphere n).top) (hp : p ∈ W)
    (hf : ∀ x ∈ W, f x = p) (A : Ambient (TestSpace.sphere n).top)
    (hA : sphereObjects n s A) (hAs : CompactSupportIn W A) :
    sphereObjects n s ((derivedPush (TopCat.ofHom f)).obj A) ∧
      CompactSupportIn W ((derivedPush (TopCat.ofHom f)).obj A) := by
  have htest : testObjects (TestSpace.sphere n).top A := by
    cases s with
    | false => exact hA
    | true => exact Submission.Lib.HS304SemialgebraicWitt.semialgebraicObjects_le n A hA
  obtain ⟨V, ⟨e⟩⟩ := sphere_endpoint_point_image f W p hf ⟨A, htest⟩ hAs
  constructor
  · cases s with
    | false =>
      exact Submission.Lib.HS304CompactSourceFunctors.derivedPush_testObjects
        (TopCat.ofHom f) A htest
    | true =>
      exact (semialgebraicObjects n).prop_of_iso e.symm
        (semialgebraic_constant_push TestSpace.point.top p V.obj V.property)
  · obtain ⟨K, hK, hKp, hzero⟩ := compactSupportIn_endpoint f W p hf A hAs
    exact ⟨K, hK, hKp.trans (Set.singleton_subset_iff.mpr hp), hzero⟩

/-- Both native presentations and compact support are preserved by the
actual global cylinder with the prescribed two-stage regional formula. -/
theorem native_globalCylinder_preserves {n : ℕ} (s : Bool)
    (W : TopologicalSpace.Opens (TestSpace.sphere n).top)
    (c p : (TestSpace.sphere n).top)
    (hW : (W : Set _) ⊆ centerChart n c) (hp : p ∈ centerChart n c)
    (H : C(unitInterval × (TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (hH : TwoStageOn W c p H)
    (hStays : ∀ (t : unitInterval) (x : (TestSpace.sphere n).top), x ∈ W → H (t, x) ∈ W)
    (A : Ambient (TestSpace.sphere n).top) (hA : sphereObjects n s A)
    (hAs : CompactSupportIn W A) :
    sphereObjects n s ((globalCylinderFunctor H).obj A) ∧
      CompactSupportIn W ((globalCylinderFunctor H).obj A) := by
  constructor
  · cases s with
    | false => exact globalCylinderFunctor_testObjects H A hA
    | true =>
      exact globalCylinderFunctor_semialgebraic_of_compact_support
        W c p hW hp H hH A hA hAs
  · exact compactSupportIn_sphereCylinder H W (fun z => hStays z.1 z.2) A hAs

/-- The endpoint recognition statement also accepts an ambient native object. -/
theorem native_endpoint_point_image {n : ℕ} (s : Bool)
    (f : C((TestSpace.sphere n).top, (TestSpace.sphere n).top))
    (W : Set (TestSpace.sphere n).top) (p : (TestSpace.sphere n).top)
    (hf : ∀ x ∈ W, f x = p) (A : Ambient (TestSpace.sphere n).top)
    (hA : sphereObjects n s A) (hAs : CompactSupportIn W A) :
    ∃ V : TestCategory TestSpace.point.top,
      Nonempty ((derivedPush (TopCat.ofHom f)).obj A ≅
        (derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).obj V.obj) := by
  have htest : testObjects (TestSpace.sphere n).top A := by
    cases s with
    | false => exact hA
    | true => exact Submission.Lib.HS304SemialgebraicWitt.semialgebraicObjects_le n A hA
  exact sphere_endpoint_point_image f W p hf ⟨A, htest⟩ hAs

/-- Every actual point push belongs to either native sphere category and
has compact support inside any region containing the point. -/
theorem native_point_push {n : ℕ} (s : Bool) (W : Set (TestSpace.sphere n).top)
    (p : (TestSpace.sphere n).top) (hp : p ∈ W)
    (V : TestCategory TestSpace.point.top) :
    sphereObjects n s
      ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).obj V.obj) ∧
    CompactSupportIn W
      ((derivedPush (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p))).obj V.obj) := by
  constructor
  · cases s with
    | false =>
      exact Submission.Lib.HS304CompactSourceFunctors.derivedPush_testObjects
        (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p)) V.obj V.property
    | true => exact semialgebraic_constant_push TestSpace.point.top p V.obj V.property
  · letI : CompactSpace TestSpace.point.top := by
      change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
      exact isCompact_iff_compactSpace.mp isCompact_singleton
    letI : T2Space TestSpace.point.top :=
      Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
    letI : T2Space (TestSpace.sphere n).top :=
      Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 _
    apply compactSupportIn_derivedPush
      (TopCat.ofHom (ContinuousMap.const TestSpace.point.top p)) V.obj Set.univ isCompact_univ
      (by intro x hx; exact (hx (Set.mem_univ x)).elim)
    rintro _ ⟨x, hx, rfl⟩
    exact hp

end
end Submission.Obl.hs304_supported_global_region_contraction
