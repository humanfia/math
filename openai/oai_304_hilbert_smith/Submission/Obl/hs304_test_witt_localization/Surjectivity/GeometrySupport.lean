-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/GeometrySupport.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.PointSupport
import Submission.Obl.hs304_test_witt_localization.Surjectivity.NeutralReflection
import Submission.Lib.HS304TranslatedDuality.Signs
import Submission.Obl.hs304_compact_source_germ_calculus.Support
import Submission.Lib.HS304SphereWittInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits Opposite Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_compact_source_germ_calculus
open Submission.Obl.hs304_open_core_image_duality
open Submission.Lib.HS304TranslatedDuality

noncomputable section

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance : HasDerivedCategory (ModuleCat.{0} ℝ) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance (X : TestSpace) : T2Space X.top :=
  Submission.Lib.HS304CompactSourceFunctors.testSpace_t2 X
local instance : CompactSpace TestSpace.point.top := by
  change CompactSpace ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))
  exact isCompact_iff_compactSpace.mp isCompact_singleton

/-- Bundle the specified geometric push and its specified exact structure. -/
def geometryExactPush {j : ℕ} (T : Geometry j) (X Y : TestSpace) (f : C(X.top, Y.top)) :
    ExactDualityFunctor (T.duality X) (T.duality Y) where
  toDualityFunctor := T.push X Y f
  additive := T.pushAdditive X Y f
  commShift := T.pushShift X Y f
  distinguished := T.pushDistinguished X Y f
  comparisonShift := T.comparisonShift X Y f

/-- Compact cohomology support is transported by any actual geometric push. -/
theorem geometryPush_supported {j : ℕ} (T : Geometry j) (X Y : TestSpace)
    (f : C(X.top, Y.top)) (A : TestCategory X.top) (S : Set X.top) (hS : IsCompact S)
    (hA : SupportedIn X.top A.obj S) :
    SupportedIn Y.top ((T.push X Y f).functor.obj A).obj (f '' S) := by
  have h := pushforward_cohomology_supported (K := ℝ) (TopCat.ofHom f) A.obj S hS hA
  change SupportedIn Y.top ((derivedPush (TopCat.ofHom f)).obj A.obj) (f '' S) at h
  exact h.of_iso ((T.underlyingPush X Y f).app A).symm

/-- Every actual point-inclusion image is supported at that point. -/
theorem geometryPointImage_supported {j : ℕ} (T : Geometry j) (X : TestSpace)
    (b : X.top) {A : TestCategory X.top}
    (hA : (T.push TestSpace.point X (pointInclusion X b)).functor.essImage A) :
    SupportedIn X.top A.obj {b} := by
  obtain ⟨B, ⟨e⟩⟩ := hA
  have hB : SupportedIn TestSpace.point.top B.obj Set.univ := by
    intro x hx
    exact (hx (Set.mem_univ x)).elim
  have h := geometryPush_supported T TestSpace.point X (pointInclusion X b) B
    Set.univ isCompact_univ hB
  have hsub : pointInclusion X b '' Set.univ ⊆ ({b} : Set X.top) := by
    rintro _ ⟨x, _, rfl⟩
    exact Set.mem_singleton b
  exact (h.mono hsub).of_iso ((testInclusion X.top).mapIso e)

/-- Actual neutrality of a point-supported neighboring form has an actual
point-supported lagrangian. Ordinary composition suffices for this reflection. -/
theorem exists_point_supported_neighbor_lagrangian {j : ℕ} (T : Geometry j)
    (X : TestSpace) (b : X.top) (B : (neighborDuality (T.duality X) (T.exact X)).Form)
    (hB : SupportedIn X.top B.obj.obj {b}) (hneutral : B.IsNeutral) :
    ∃ L : B.Lagrangian, SupportedIn X.top L.obj.obj {b} := by
  let I := neighborFunctor (T.exact TestSpace.point) (T.exact X)
    (geometryExactPush T TestSpace.point X (pointInclusion X b))
  let P := neighborFunctor (T.exact X) (T.exact TestSpace.point)
    (geometryExactPush T X TestSpace.point (pointProjection X))
  let ff := Submission.Obl.hs304_compact_form_lift.corePushFullyFaithful
    (TopCat.ofHom (pointInclusion X b)) (pointInclusion_closed X b).isEmbedding.isInducing
    I.functor (T.underlyingPush TestSpace.point X (pointInclusion X b))
  letI := ff.full
  letI := ff.faithful
  obtain ⟨c⟩ := T.compositionComparison TestSpace.point X TestSpace.point
    (pointInclusion X b) (pointProjection X)
  obtain ⟨d⟩ := T.identityComparison TestSpace.point
  let e : I.functor ⋙ P.functor ≅ 𝟭 (TestCategory TestSpace.point.top) :=
    c.iso ≪≫ eqToIso (congrArg
      (fun f => (T.push TestSpace.point TestSpace.point f).functor)
      (pointProjection_comp_pointInclusion X b)) ≪≫ d.iso
  letI : (I.functor ⋙ P.functor).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  have hIB : I.functor.essImage B.obj := by
    refine ⟨P.functor.obj B.obj, ⟨?_⟩⟩
    exact pointSupportedCoreIso X b I.functor P.functor
      (T.underlyingPush TestSpace.point X (pointInclusion X b))
      (T.underlyingPush X TestSpace.point (pointProjection X)) B.obj
      (fun x hx => hB x (by simpa only [Set.mem_singleton_iff] using hx))
  obtain ⟨L, hL⟩ := exists_lagrangian_in_image I P B hIB hneutral
  exact ⟨L, geometryPointImage_supported T X b hL⟩

end
end Submission.Obl.hs304_test_witt_localization.Surjectivity
