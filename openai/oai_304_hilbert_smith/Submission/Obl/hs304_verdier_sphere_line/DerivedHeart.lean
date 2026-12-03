import Submission.Obl.hs304_verdier_sphere_line.Gluing

/-!
# Degree-zero objects of the bounded below derived sheaf category

The pinned derived open restriction of an `OpenRestriction` commutes with
degree-zero objects, naturally. An object whose restrictions to two charts
covering the space are degree-zero sheaves is itself a degree-zero sheaf,
whose naive restrictions are the given sheaves.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance heartDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance heartRestrictionAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

local instance heartRestrictionExact {X U : TestSpace} (i : C(U.top, X.top))
    (hi : IsOpenEmbedding i) : (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

section Single

variable (X : TopCat.{0})

/-- Degree-zero complexes as bounded below complexes. -/
def singlePlusFunctor : RealSheaf X ⥤ CochainComplex.Plus (RealSheaf X) :=
  ObjectProperty.lift _ (CochainComplex.singleFunctor (RealSheaf X) 0)
    (fun _ => ⟨0, inferInstance⟩)

/-- The degree-zero functor of the bounded below derived category is the
localization of degree-zero complexes, naturally. -/
def singleIsoQ :
    DerivedCategory.Plus.singleFunctor (RealSheaf X) 0 ≅
      singlePlusFunctor X ⋙ DerivedCategory.Plus.Q :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (DerivedCategory.Plus.singleFunctorιIso _ 0 ≪≫ DerivedCategory.singleFunctorIsoCompQ _ 0 ≪≫
      (Functor.isoWhiskerLeft (singlePlusFunctor X)
        (DerivedCategory.Plus.QCompιIso (RealSheaf X))).symm)

/-- The degree-zero functor of the bounded below derived category is fully faithful. -/
def singleFullyFaithful : (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := DerivedCategory.Plus.ι)
    ((Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor (RealSheaf X) 0)).ofIso
      (DerivedCategory.Plus.singleFunctorιIso _ 0).symm)

end Single

/-- An additive functor commutes with degree-zero bounded below complexes. -/
def mapSinglePlus {X Y : TopCat.{0}} (F : RealSheaf X ⥤ RealSheaf Y) [F.Additive] :
    singlePlusFunctor X ⋙ F.mapCochainComplexPlus ≅ F ⋙ singlePlusFunctor Y :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0)

/-- The pinned derived restriction on degree-zero objects is the naive
restriction, naturally. -/
def restrictSingleIso {X U : TestSpace} {i : C(U.top, X.top)} {hi : IsOpenEmbedding i}
    (ρ : OpenRestriction X U i hi) :
    DerivedCategory.Plus.singleFunctor (RealSheaf X.top) 0 ⋙ ρ.functor ≅
      openSheafRestriction i hi ⋙ DerivedCategory.Plus.singleFunctor (RealSheaf U.top) 0 :=
  Functor.isoWhiskerRight (singleIsoQ X.top) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ρ.comparison.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapSinglePlus (openSheafRestriction i hi)) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (singleIsoQ U.top).symm

/-- Homology of the localization of a bounded below complex. -/
def homologyQIso {X : TopCat.{0}} (K : CochainComplex.Plus (RealSheaf X)) (r : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).obj (DerivedCategory.Plus.Q.obj K) ≅
      K.obj.homology r :=
  (DerivedCategory.homologyFunctor _ r).mapIso ((DerivedCategory.Plus.QCompιIso _).app K) ≪≫
    (DerivedCategory.homologyFunctorFactors _ r).app K.obj

/-- Exact naive restriction commutes with homology of complexes. -/
def restrictHomologyIso {X U : TestSpace} (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (K : CochainComplex (RealSheaf X.top) ℤ) (r : ℤ) :
    (((openSheafRestriction i hi).mapHomologicalComplex _).obj K).homology r ≅
      (openSheafRestriction i hi).obj (K.homology r) :=
  (K.sc r).mapHomologyIso (openSheafRestriction i hi)

/-- An object whose restrictions to two covering charts are degree-zero
sheaves is a degree-zero sheaf whose naive restrictions are those sheaves. -/
theorem exists_single_of_two_charts {X U₁ U₂ : TestSpace} {i₁ : C(U₁.top, X.top)}
    {i₂ : C(U₂.top, X.top)} {hi₁ : IsOpenEmbedding i₁} {hi₂ : IsOpenEmbedding i₂}
    (ρ₁ : OpenRestriction X U₁ i₁ hi₁) (ρ₂ : OpenRestriction X U₂ i₂ hi₂)
    (hcov : ∀ x : X.top, x ∈ Set.range i₁ ∨ x ∈ Set.range i₂)
    (E : Ambient X.top) (G₁ : RealSheaf U₁.top) (G₂ : RealSheaf U₂.top)
    (e₁ : ρ₁.functor.obj E ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj G₁)
    (e₂ : ρ₂.functor.obj E ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj G₂) :
    ∃ F : RealSheaf X.top, Nonempty (E ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj F) ∧
      Nonempty ((openSheafRestriction i₁ hi₁).obj F ≅ G₁) ∧
      Nonempty ((openSheafRestriction i₂ hi₂).obj F ≅ G₂) := by
  classical
  have : (DerivedCategory.Plus.Q : CochainComplex.Plus (RealSheaf X.top) ⥤ _).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso (RealSheaf X.top))
  let K := DerivedCategory.Plus.Q.objPreimage E
  let eK : DerivedCategory.Plus.Q.obj K ≅ E := DerivedCategory.Plus.Q.objObjPreimageIso E
  have hloc : ∀ {U : TestSpace} {i : C(U.top, X.top)} {hi : IsOpenEmbedding i}
      (ρ : OpenRestriction X U i hi) (G : RealSheaf U.top)
      (_e : ρ.functor.obj E ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj G) (r : ℤ), r ≠ 0 →
      IsZero ((openSheafRestriction i hi).obj (K.obj.homology r)) := by
    intro U i hi ρ G e r hr
    have hz : IsZero ((DerivedCategory.Plus.homologyFunctor (RealSheaf U.top) r).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) := by
      rcases lt_or_gt_of_ne hr with h | h
      · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 r h
      · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 r h
    refine hz.of_iso ?_
    exact (restrictHomologyIso i hi K.obj r).symm ≪≫
      (homologyQIso ((openSheafRestriction i hi).mapCochainComplexPlus.obj K) r).symm ≪≫
      (DerivedCategory.Plus.homologyFunctor _ r).mapIso
        (ρ.comparison.app K ≪≫ ρ.functor.mapIso eK ≪≫ e)
  have hvan : ∀ r : ℤ, r ≠ 0 → IsZero (K.obj.homology r) := by
    intro r hr
    apply isZero_of_pullbacks (twoMaps_isOpenEmbedding (ι₁ := TopCat.ofHom i₁)
      (ι₂ := TopCat.ofHom i₂) hi₁ hi₂) (twoMaps_cover hcov)
    intro b
    cases b
    · exact hloc ρ₂ G₂ e₂ r hr
    · exact hloc ρ₁ G₁ e₁ r hr
  have hE : ∀ r : ℤ, r ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor (RealSheaf X.top) r).obj E.obj) := fun r hr =>
    (hvan r hr).of_iso ((DerivedCategory.Plus.homologyFunctor _ r).mapIso eK.symm ≪≫
      homologyQIso K r)
  have hGE : E.obj.IsGE 0 := by
    rw [DerivedCategory.isGE_iff]
    intro r hr
    exact hE r hr.ne
  have hLE : E.obj.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro r hr
    exact hE r hr.ne'
  obtain ⟨F, ⟨eF⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E.obj 0
  let eE : E ≅ (DerivedCategory.Plus.singleFunctor _ 0).obj F :=
    (ObjectProperty.fullyFaithfulι _).preimageIso
      (eF ≪≫ ((DerivedCategory.Plus.singleFunctorιIso _ 0).app F).symm)
  refine ⟨F, ⟨eE⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact (singleFullyFaithful U₁.top).preimageIso
      (((restrictSingleIso ρ₁).app F).symm ≪≫ ρ₁.functor.mapIso eE.symm ≪≫ e₁)
  · exact (singleFullyFaithful U₂.top).preimageIso
      (((restrictSingleIso ρ₂).app F).symm ≪≫ ρ₂.functor.mapIso eE.symm ≪≫ e₂)

end

end Submission.Obl.hs304_verdier_sphere_line
