import Submission.Obl.hs304_ball_dual_basis_sections.HomComparisons
import Submission.Obl.hs304_verdier_sphere_line.DerivedHeart
import Submission.Obl.hs304_verdier_sphere_line.ConstantComplexEndomorphisms
import Submission.Obl.hs304_verdier_core_stability.Concentration

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_ball_dual_basis_sections

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance freeDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance freeSheafLinear (X : TopCat.{0}) :
    Linear ℝ (RealSheaf X) := realSheafLinear X
local instance freeAmbientLinear (X : TopCat.{0}) :
    Linear ℝ (Ambient X) := ambientLinear X
local instance forgetSheafLinear (X : TopCat.{0}) :
    (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).Linear ℝ where
  map_smul _ _ := rfl

/-- The free module presheaf on each open representable. -/
def freePresheaf (X : TopCat.{0}) : Opens X ⥤ (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free ℝ)

/-- Its actual sheafification, with the canonical extension maps. -/
def freeOpenSheaf (X : TopCat.{0}) : Opens X ⥤ RealSheaf X :=
  freePresheaf X ⋙ presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)

/-- The free-forgetful adjunction followed by Yoneda represents sections. -/
def freePresheafHomEquiv (X : TopCat.{0}) (U : Opens X)
    (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ) :
    ((freePresheaf X).obj U ⟶ F) ≃ₗ[ℝ] F.obj (op U) where
  toEquiv := (((ModuleCat.adj ℝ).whiskerRight (Opens X)ᵒᵖ).homEquiv
    (yoneda.obj U) F).trans yonedaEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem freePresheafHomEquiv_apply (X : TopCat.{0}) (U : Opens X)
    (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ) (g : (freePresheaf X).obj U ⟶ F) :
    freePresheafHomEquiv X U F g =
      (g.app (op U)) (ModuleCat.freeMk (𝟙 U)) := rfl

theorem freePresheafHomEquiv_naturality (X : TopCat.{0}) {U V : Opens X}
    (i : U ⟶ V) (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} ℝ)
    (g : (freePresheaf X).obj V ⟶ F) :
    freePresheafHomEquiv X U F ((freePresheaf X).map i ≫ g) =
      F.map i.op (freePresheafHomEquiv X V F g) := by
  rw [freePresheafHomEquiv_apply, freePresheafHomEquiv_apply]
  change (g.app (op U)) ((ModuleCat.free ℝ).map (yoneda.map i |>.app (op U))
    (ModuleCat.freeMk (𝟙 U))) = _
  rw [ModuleCat.free_map_apply]
  change (g.app (op U)) (ModuleCat.freeMk (𝟙 U ≫ i)) = _
  have h := congrArg (fun k => k (ModuleCat.freeMk (𝟙 V))) (g.naturality i.op)
  change (g.app (op U)) ((ModuleCat.free ℝ).map (↾fun h => i ≫ h)
      (ModuleCat.freeMk (𝟙 V))) =
    F.map i.op ((g.app (op V)) (ModuleCat.freeMk (𝟙 V))) at h
  rw [ModuleCat.free_map_apply] at h
  change (g.app (op U)) (ModuleCat.freeMk (i ≫ 𝟙 V)) = _ at h
  simpa only [Category.comp_id, Category.id_comp] using h

/-- Sheafification retains this section-representing property. -/
def freeOpenSheafHomEquiv (X : TopCat.{0}) (U : Opens X) (F : RealSheaf X) :
    ((freeOpenSheaf X).obj U ⟶ F) ≃ₗ[ℝ] F.obj.obj (op U) :=
  (adjunctionLinearEquiv
    (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ))
      ((freePresheaf X).obj U) F).trans (freePresheafHomEquiv X U F.obj)

theorem freeOpenSheafHomEquiv_naturality (X : TopCat.{0}) {U V : Opens X}
    (i : U ⟶ V) (F : RealSheaf X) (g : (freeOpenSheaf X).obj V ⟶ F) :
    freeOpenSheafHomEquiv X U F ((freeOpenSheaf X).map i ≫ g) =
      F.obj.map i.op (freeOpenSheafHomEquiv X V F g) := by
  dsimp [freeOpenSheafHomEquiv, adjunctionLinearEquiv]
  rw [show (freeOpenSheaf X).map i =
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).map
      ((freePresheaf X).map i) from rfl]
  erw [Adjunction.homEquiv_naturality_left]
  apply freePresheafHomEquiv_naturality

/-- The represented section diagram, with its real module structure. -/
def freeOpenSheafSectionsIso (X : TopCat.{0}) (F : RealSheaf X) :
    (freeOpenSheaf X).op ⋙ (linearYoneda ℝ (RealSheaf X)).obj F ≅ F.obj :=
  NatIso.ofComponents (fun U => (freeOpenSheafHomEquiv X U.unop F).toModuleIso)
    (by
      intro U V i
      ext g
      exact freeOpenSheafHomEquiv_naturality X i.unop F g)

/-- Fully faithful passage to single complexes, including a universe lift. -/
def singleHomEquiv (X : TopCat.{0}) (q : ℤ) (A B : RealSheaf X) :
    (A ⟶ B) ≃ₗ[ℝ]
      ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj A ⟶
        (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj B) := by
  let S := DerivedCategory.Plus.singleFunctor (RealSheaf X) q
  haveI : S.Faithful := Functor.Faithful.of_comp_iso
    (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) q)
  haveI : S.Full := Functor.Full.of_comp_faithful_iso
    (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) q)
  refine
    { toEquiv := (Functor.FullyFaithful.ofFullyFaithful S).homEquiv
      map_add' := fun _ _ => S.map_add
      map_smul' := ?_ }
  intro r f
  apply DerivedCategory.Plus.ι.map_injective
  change (DerivedCategory.singleFunctor (RealSheaf X) q).map (r • f) =
    r • (DerivedCategory.singleFunctor (RealSheaf X) q).map f
  exact (DerivedCategory.singleFunctor (RealSheaf X) q).map_smul r f

/-- Maps between sheaves placed in a common degree are exactly sheaf maps. -/
def singleYonedaIso (X : TopCat.{0}) (q : ℤ) (F : RealSheaf X) :
    (linearYoneda ℝ (RealSheaf X)).obj F ⋙ ModuleCat.uliftFunctor.{1,0} ℝ ≅
      (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).op ⋙
        (linearYoneda ℝ (Ambient X)).obj
          ((DerivedCategory.Plus.singleFunctor (RealSheaf X) q).obj F) :=
  NatIso.ofComponents (fun A =>
    (ULift.moduleEquiv.trans (singleHomEquiv X q A.unop F)).toModuleIso)
    (by
      intro A B f
      ext g
      change (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map
          (f.unop ≫ g.down) =
        (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map f.unop ≫
          (DerivedCategory.Plus.singleFunctor (RealSheaf X) q).map g.down
      exact Functor.map_comp _ _ _)

/-- Concentration represents the cohomology sections by shifted free tests. -/
def concentratedSectionsIso (X : TopCat.{0}) (A : Ambient X) (q : ℤ)
    (hA : ∀ r : ℤ, r ≠ q → CategoryTheory.Limits.IsZero (cohomologySheaf X A r)) :
    (cohomologySheaf X A q).obj ⋙ ModuleCat.uliftFunctor.{1,0} ℝ ≅
      ((freeOpenSheaf X ⋙ DerivedCategory.Plus.singleFunctor (RealSheaf X) 0) ⋙
        shiftFunctor (Ambient X) (-q)).op ⋙ (linearYoneda ℝ (Ambient X)).obj A := by
  let H := cohomologySheaf X A q
  let e := Submission.Obl.hs304_verdier_core_stability.concentratedIsoSingle X A q hA
  let s : ((freeOpenSheaf X ⋙ DerivedCategory.Plus.singleFunctor (RealSheaf X) 0) ⋙
      shiftFunctor (Ambient X) (-q)) ≅
      freeOpenSheaf X ⋙ DerivedCategory.Plus.singleFunctor (RealSheaf X) q :=
    Functor.isoWhiskerLeft (freeOpenSheaf X)
      ((DerivedCategory.Plus.singleFunctors (RealSheaf X)).shiftIso (-q) q 0 (by omega))
  exact Functor.isoWhiskerRight (freeOpenSheafSectionsIso X H).symm
      (ModuleCat.uliftFunctor.{1,0} ℝ) ≪≫
    Functor.isoWhiskerLeft (freeOpenSheaf X).op (singleYonedaIso X q H) ≪≫
    Functor.isoWhiskerLeft (freeOpenSheaf X ⋙
      DerivedCategory.Plus.singleFunctor (RealSheaf X) q).op
      ((linearYoneda ℝ (Ambient X)).mapIso e.symm) ≪≫
    Functor.isoWhiskerRight (NatIso.op s) ((linearYoneda ℝ (Ambient X)).obj A)

end

end Submission.Obl.hs304_ball_dual_basis_sections
