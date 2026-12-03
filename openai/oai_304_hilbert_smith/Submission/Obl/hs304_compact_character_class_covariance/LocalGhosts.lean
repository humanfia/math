import Submission.Obl.hs304_compact_character_class_covariance.Ghosts
import Submission.Obl.hs304_compact_character_class_covariance.NativeNilpotent

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_compact_character_class_covariance

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib
open HS304SheafWitt HS304CharacterGeometry

noncomputable section

local instance ghostDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance ghostCoreTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated := testObjects_triangulated X
local instance ghostLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated
local instance ghostAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

set_option warn.classDefReducibility false in
private def rationalLinearOfReal {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] :
    Linear ℚ C where
  homModule X Y := Module.compHom (X ⟶ Y) (algebraMap ℚ ℝ)
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z ((algebraMap ℚ ℝ) r) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f ((algebraMap ℚ ℝ) r) g

/-- Boundedness in the specified local category turns a cohomologically zero
endomorphism into an actual nilpotent endomorphism in that category. -/
theorem local_ghost_isNilpotent (X : TestSpace) (L : LocalCategoryData X)
    (A : LocalCategory L) (f : End A)
    (hf : ∀ r : ℤ, ((localInclusion L) ⋙
      DerivedCategory.Plus.homologyFunctor (RealSheaf X.top) r).map f = 0) : IsNilpotent f := by
  obtain ⟨a, b, hA⟩ := L.bounded A
  have hn := plus_ghost_isNilpotent A.obj a b hA ((localInclusion L).map f) hf
  exact functor_reflects_nilpotence (localInclusion L) A f hn

/-- Cohomologically equal punctured projectors define exactly the same
integral projector class after any of the given native germ lifts. -/
theorem germProjectorClass_eq_of_cohomology {j : ℕ} (T : Geometry j)
    (X : TestSpace) (U : Opens X.top) (Q : LocalizedTheory T X U)
    [hs : (supportIn T X U).IsTriangulated] (G : Q.Germs)
    (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form) {Γ : Type*}
    (P P' : HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)) Γ)
    (E : Set Γ)
    (hE : ∀ r : ℤ,
      ((localInclusion (T.localData (puncture X b))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) r).map (P.projector E) =
      ((localInclusion (T.localData (puncture X b))) ⋙
        DerivedCategory.Plus.homologyFunctor (RealSheaf (puncture X b).top) r).map (P'.projector E)) :
    nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A)
      (G.mapProjectors Q b hb A P) E =
    nativeProjectorClass Q.duality (Q.projection.toDualityFunctor.mapForm A)
      (G.mapProjectors Q b hb A P') E := by
  letI : Linear ℚ (LocalCategory (T.localData (puncture X b))) := rationalLinearOfReal
  letI : (elementaryDuality (T.localTheory.duality (puncture X b))).functor.Additive :=
    (T.localTheory.duality (puncture X b)).additive
  let F := elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)
  have hn : IsNilpotent (R := End F.obj) (P.projector E - P'.projector E) := by
    apply local_ghost_isNilpotent (puncture X b) (T.localData (puncture X b)) F.obj
    intro r
    simp only [Functor.map_sub, hE r, sub_self]
  obtain ⟨u, hu⟩ := projectorIsometry_of_nilpotent_difference
    (elementaryDuality (T.localTheory.duality (puncture X b))) F
    (P.projector E) (P'.projector E) (P.idempotent E) (P'.idempotent E)
    (P.selfAdjoint E) (P'.selfAdjoint E) hn
  obtain ⟨v, hv⟩ := G.isometry b hb A u
  apply nativeProjectorClass_isometry Q.duality
    (Q.projection.toDualityFunctor.mapForm A) (Q.projection.toDualityFunctor.mapForm A)
    (G.mapProjectors Q b hb A P) (G.mapProjectors Q b hb A P') v E
  change G.hom b hb A.obj A.obj (P.projector E) ≫ v.iso.hom =
    v.iso.hom ≫ G.hom b hb A.obj A.obj (P'.projector E)
  rw [hv, ← G.composition b hb A.obj A.obj A.obj,
    ← G.composition b hb A.obj A.obj A.obj, hu]

end
end Submission.Obl.hs304_compact_character_class_covariance
