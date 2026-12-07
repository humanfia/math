import Submission.Obl.hs304_ball_basis_compact_cohomology.Basic
import Submission.Obl.hs304_ball_basis_compact_cohomology.DegreeZero
import Submission.Obl.hs304_ball_basis_compact_cohomology.PointSections
import Submission.Obl.hs304_compact_source_germ_calculus.Poly.SubsetUnionTriangle

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_compact_source_germ_calculus.Poly

noncomputable section

local instance acyclicRestrictionDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance acyclicRestrictionPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat ℝ) f).Additive where
  map_add := by intros; rfl

/-- On acyclic degree-zero inputs, an isomorphism under the ordinary
left-exact functor is already an isomorphism under its actual total derived functor. -/
theorem derivedSingleMap_isIso_of_ordinary
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    {A B : C} (f : A ⟶ B) (hf : IsIso (F.map f))
    (hA : ∀ r : ℤ, r ≠ 0 → IsZero ((DerivedCategory.Plus.homologyFunctor D r).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj A))))
    (hB : ∀ r : ℤ, r ≠ 0 → IsZero ((DerivedCategory.Plus.homologyFunctor D r).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj B)))) :
    IsIso (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) := by
  rw [DerivedCategory.Plus.isIso_iff]
  intro r
  by_cases hr : r = 0
  · subst r
    let e := DegreeZero.derivedSingleZeroCohomologyNatIso F
    have hn := e.hom.naturality f
    dsimp only [Functor.comp_map] at hn
    letI : IsIso (F.map f) := hf
    haveI : IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
        (F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor C 0).map f)) ≫
          e.hom.app B) := by
      rw [hn]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (e.hom.app B)
  · exact (hA r hr).isIso (hB r hr) _

/-- Ordinary restriction between two nonempty connected supports is invertible
after direct image to a singleton. -/
theorem ordinarySubsetRestriction_isIso {X P : TopCat.{0}} [Subsingleton P]
    (p : X ⟶ P) {A B : Set X} (hBA : B ⊆ A) (hB : B.Nonempty)
    [PreconnectedSpace A] [PreconnectedSpace B] :
    IsIso ((TopCat.Sheaf.pushforward (ModuleCat ℝ) p).map
      (subsetCoefficientRestriction ℝ X A B hBA)) := by
  let q : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let C : Set (TopCat.of A) := Subtype.val ⁻¹' B
  let e := nestedSubsetCoefficientIso X A B hBA
  let F := TopCat.Sheaf.pushforward (ModuleCat ℝ) p
  let G := TopCat.Sheaf.pushforward (ModuleCat ℝ) q
  have hC : C.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨b, hBA hb⟩, hb⟩
  letI : PreconnectedSpace C :=
    (nestedSubsetHomeomorph X A B hBA).symm.surjective.denseRange.preconnectedSpace
      (nestedSubsetHomeomorph X A B hBA).symm.continuous
  have he : G.map (ambientCoefficientRestriction ℝ (TopCat.of A) C) ≫ e.hom =
      subsetCoefficientRestriction ℝ X A B hBA := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    ext s
    rfl
  rw [← he, Functor.map_comp]
  haveI : IsIso (F.map (G.map (ambientCoefficientRestriction ℝ (TopCat.of A) C))) := by
    change IsIso ((TopCat.Sheaf.pushforward (ModuleCat ℝ) (q ≫ p)).map
      (Submission.Obl.hs304_semialgebraic_sphere_duality.ambientCoefficientRestriction C))
    exact pointRestriction_isIso (q ≫ p) C hC
  infer_instance

/-- Acyclic connected closed supports have invertible actual derived
coefficient restriction to any nonempty connected acyclic sub-support. -/
theorem derivedSubsetRestriction_isIso_of_concentration
    {X P : TopCat.{0}} [Subsingleton P] (p : X ⟶ P)
    {A B : Set X} (hBA : B ⊆ A) (hB : B.Nonempty)
    [PreconnectedSpace A] [PreconnectedSpace B]
    (hAz : ∀ r : ℤ, r ≠ 0 → IsZero (cohomologySheaf P
      ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        (subsetCoefficientSheaf ℝ X A))) r))
    (hBz : ∀ r : ℤ, r ≠ 0 → IsZero (cohomologySheaf P
      ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj
        (subsetCoefficientSheaf ℝ X B))) r)) :
    IsIso ((derivedPush p).map
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map
        (subsetCoefficientRestriction ℝ X A B hBA))) :=
  derivedSingleMap_isIso_of_ordinary (TopCat.Sheaf.pushforward (ModuleCat ℝ) p)
    (subsetCoefficientRestriction ℝ X A B hBA)
    (ordinarySubsetRestriction_isIso p hBA hB) hAz hBz

end
end Submission.Obl.hs304_ball_basis_compact_cohomology.Cylinder
