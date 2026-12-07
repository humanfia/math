import Submission.Obl.hs304_compact_character_class_covariance.AmbientGerm
import Submission.Obl.hs304_compact_character_class_covariance.SphereOpenScalar

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits Topology
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_compact_character_class_covariance
open Submission.Obl.hs304_compact_source_germ_calculus
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance ghostRestrictionDerived (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance ghostRestrictionLocal {X : TestSpace} (M : LocalCategoryData X) :
    M.objects.IsTriangulated := M.triangulated
local instance ghostRestrictionOpenAdditive {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Additive :=
  sphereRigidityOpenAdditive i hi
local instance ghostRestrictionOpenExact {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).PreservesHomology :=
  sphereRigidityOpenExact i hi
local instance ghostRestrictionOpenLinear {X Y : TopCat.{0}} (i : X ⟶ Y)
    (hi : IsOpenEmbedding i) : (openModuleRestriction ℝ i hi).Linear ℝ :=
  sphereRigidityOpenLinear i hi

/-- An actual cohomologically zero endomorphism stays so after native
restriction to any open subspace. -/
theorem nativeRestriction_homology_map_zero {j : ℕ} (T : Geometry j)
    (X N : TestSpace) (i : C(N.top, X.top)) (hi : IsOpenEmbedding i)
    (A : LocalCategory (T.localData X)) (f : End A)
    (hf : ∀ q : ℤ, (localInclusion (T.localData X) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) q).map f = 0) :
    ∀ q : ℤ, (localInclusion (T.localData N) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q).map
        ((T.localTheory.restrict X N i hi).functor.map f) = 0 := by
  intro q
  let H := DerivedCategory.Plus.homologyFunctor (RealSheaf N.top) q
  let R := derivedRestriction (TopCat.ofHom i) hi
  let e := Functor.isoWhiskerRight (localRestrictionAmbientIso T X N i hi) H
  have hzero : H.map (R.map ((localInclusion (T.localData X)).map f)) = 0 := by
    have h := exactDerived_homology_map_scalar
      (openModuleRestriction ℝ (TopCat.ofHom i) hi) A.obj q
      ((localInclusion (T.localData X)).map f) 0
      (by simpa only [Functor.comp_map, zero_smul] using hf q)
    simpa only [zero_smul] using h
  have hn := e.hom.naturality f
  change H.map ((localInclusion (T.localData N)).map
    ((T.localTheory.restrict X N i hi).functor.map f)) ≫ e.hom.app A =
      e.hom.app A ≫ H.map (R.map ((localInclusion (T.localData X)).map f)) at hn
  rw [hzero, comp_zero] at hn
  change H.map ((localInclusion (T.localData N)).map
    ((T.localTheory.restrict X N i hi).functor.map f)) = 0
  apply (cancel_mono (e.hom.app A)).mp
  simpa only [zero_comp] using hn

end
end Submission.Obl.hs304_concrete_character_measures
