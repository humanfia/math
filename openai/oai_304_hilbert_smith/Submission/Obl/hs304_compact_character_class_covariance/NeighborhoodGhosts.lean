import Submission.Obl.hs304_compact_character_class_covariance.NeighborhoodRoofs
import Submission.Obl.hs304_compact_character_class_covariance.LocalGhosts
import Submission.Obl.hs304_compact_character_class_covariance.Support
import Submission.Obl.hs304_compact_character_class_covariance.Projection
import Submission.Obl.hs304_open_support_localization_kernel.Support
import Submission.Obl.hs304_compact_source_germ_calculus.TestSpaces

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_proper_germ_quotient_identity
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

universe u v

local instance neighborhoodGhostDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance neighborhoodGhostTests (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance neighborhoodGhostTestLinear (X : TopCat.{0}) : Linear ℝ (TestCategory X) := testLinear X
local instance neighborhoodGhostLocal {X : TestSpace} (L : LocalCategoryData X) : L.objects.IsTriangulated := L.triangulated

/-- The fixed symmetric support condition is the literal open-source
support used by the accepted germ-roof calculus. -/
theorem supportIn_eq_openSupport {j : ℕ} (T : Geometry j) (X : TestSpace) (U : Opens X.top) :
    supportIn T X U = openSupport X (openTestSpace X U) (openTestInclusion X U) := by
  rw [Submission.Obl.hs304_open_support_localization_kernel.openSupport_eq_coreSupportIn
    X (openTestSpace X U) (openTestInclusion X U)
    (openTestInclusion_isOpenEmbedding X U).isEmbedding, range_openTestInclusion]
  funext A
  exact propext (supportIn_iff_coreSupportIn T X U A)

/-- The specified projection is also a localization for the exact
open-source support predicate in the accepted roof calculus. -/
theorem projection_isLocalization_openSupport {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U) :
    letI := Q.supportTriangulated
    Q.projection.functor.IsLocalization
      (openSupport X (openTestSpace X U) (openTestInclusion X U)).trW := by
  letI := Q.supportTriangulated
  rw [← supportIn_eq_openSupport T X U]
  exact projection_isLocalization T X U Q

/-- A locally ghost representative on any complement neighborhood is
nilpotent in every actual open-support localization. -/
theorem germRep_isNilpotent_of_cohomology {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X U : TestSpace) (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) (N : TestSpace) (k : C(N.top, X.top))
    (hk : Topology.IsOpenEmbedding k) (hN : (Set.range i)ᶜ ⊆ Set.range k)
    {B : Type u} [Category.{v} B] [Preadditive B]
    (F : TestCategory X.top ⥤ B) [F.Additive]
    (hF : F.IsLocalization (openSupport X U i).trW)
    (A : TestCategory X.top) (q : End (F.obj A))
    (a : End (((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).obj A))
    (hq : GermRep T X U i N k hk F q a)
    (ha : ∀ r : ℤ, (localInclusion (T.localData N) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map a = 0) : IsNilpotent q := by
  exact NeighborhoodRoofs.isNilpotent T hT X U i hi N k hk hN F hF hq
    (local_ghost_isNilpotent N (T.localData N) _ a ha)

/-- The criterion applies to the given native quotient and to any actual
local endomorphism representing its arrow near the closed complement. -/
theorem quotient_isNilpotent_of_neighborhood_cohomology {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X : TestSpace) (U : Opens X.top)
    (Q : LocalizedTheory T X U) [hs : (supportIn T X U).IsTriangulated]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (U : Set X.top)ᶜ ⊆ Set.range k)
    (A : TestCategory X.top) (q : End (Q.projection.functor.obj A))
    (a : End (((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).obj A))
    (hq : GermRep T X (openTestSpace X U) (openTestInclusion X U) N k hk
      Q.projection.functor q a)
    (ha : ∀ r : ℤ, (localInclusion (T.localData N) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map a = 0) : IsNilpotent q := by
  letI := Q.projection.additive
  apply germRep_isNilpotent_of_cohomology T hT X (openTestSpace X U)
    (openTestInclusion X U) (openTestInclusion_isOpenEmbedding X U) N k hk ?_
    Q.projection.functor (projection_isLocalization_openSupport T X U Q) A q a hq ha
  simpa only [range_openTestInclusion] using hN

-- The local scalar conversion is adapted from o216/x0776, 1cdadb4,
-- LocalGermGhosts.lean, keeping the instance within this proof file.
set_option warn.classDefReducibility false in
private def neighborhoodRationalLinear {B : Type*} [Category* B] [Preadditive B]
    [Linear ℝ B] : Linear ℚ B where
  homModule A A' := Module.compHom (A ⟶ A') (algebraMap ℚ ℝ)
  smul_comp A B C r f g := Linear.smul_comp A B C ((algebraMap ℚ ℝ) r) f g
  comp_smul A B C f r g := Linear.comp_smul A B C f ((algebraMap ℚ ℝ) r) g

/-- Exact native projector classes agree when their difference has an
actual locally ghost roof, without extending it over the entire puncture. -/
theorem nativeProjectorClass_eq_of_neighborhood_cohomology {j : ℕ} (T : Geometry j)
    (hT : GermLocalization T) (X : TestSpace) (U : Opens X.top)
    (Q : LocalizedTheory T X U) [hs : (supportIn T X U).IsTriangulated]
    (N : TestSpace) (k : C(N.top, X.top)) (hk : Topology.IsOpenEmbedding k)
    (hN : (U : Set X.top)ᶜ ⊆ Set.range k)
    (A : (T.duality X).Form) {Γ : Type*}
    (P P' : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm Q.duality (Q.projection.toDualityFunctor.mapForm A)) Γ)
    (E : Set Γ)
    (a : End (((T.inclusionDuality X).functor ⋙
      (T.localTheory.restrict X N k hk).functor).obj A.obj))
    (hq : GermRep T X (openTestSpace X U) (openTestInclusion X U) N k hk
      Q.projection.functor (P.projector E - P'.projector E) a)
    (ha : ∀ r : ℤ, (localInclusion (T.localData N) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) r).map a = 0) :
    nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A) P E =
      nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A) P' E := by
  letI : Linear ℝ (QuotientCategory T X U) := inferInstance
  letI : Linear ℚ (QuotientCategory T X U) := neighborhoodRationalLinear
  exact nativeProjectorClass_eq_of_nilpotent_difference Q.duality
    (Q.projection.toDualityFunctor.mapForm A) P P' E
    (quotient_isNilpotent_of_neighborhood_cohomology T hT X U Q N k hk hN A.obj _ a hq ha)

end
end Submission.Obl.hs304_compact_character_class_covariance
