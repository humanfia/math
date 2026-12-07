import Submission.Obl.hs304_regular_ball_global_form_normalization.LocalLifts
import Mathlib.Geometry.RingedSpace.Stalks
import Submission.Lib.HS304TestTopology.OpenRestriction
import Submission.Obl.hs304_semialgebraic_regular_thick_closure.Conversion

/-! Maps from finite constant sheaves specified by sections. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

variable {Y : TopCat.{0}} {ι : Type} [Fintype ι]

/-- The constant-sheaf/global-sections adjunction sends a finite list of
sections to its actual coefficient map. -/
def coefficientMap (F : RealSheaf Y) (s : ι → F.presheaf.obj (op ⊤)) :
    (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ (ι → ℝ)) ⟶ F :=
  ((constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)
    isTerminalTop).homEquiv _ F).symm (ModuleCat.ofHom (Fintype.linearCombination ℝ s))

/-- Composing a coefficient map applies the sheaf morphism to its sections. -/
theorem coefficientMap_comp {F G : RealSheaf Y} (s : ι → F.presheaf.obj (op ⊤))
    (p : F ⟶ G) :
    coefficientMap F s ≫ p = coefficientMap G (fun i => appL p ⊤ (s i)) := by
  let adj := constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)
    isTerminalTop
  have h : ModuleCat.ofHom (Fintype.linearCombination ℝ s) ≫
      ((sheafSections (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).obj
        (op ⊤)).map p =
      ModuleCat.ofHom (Fintype.linearCombination ℝ (fun i => appL p ⊤ (s i))) := by
    ext c
    change appL p ⊤ (Fintype.linearCombination ℝ s c) =
      Fintype.linearCombination ℝ (fun i => appL p ⊤ (s i)) c
    simp only [Fintype.linearCombination_apply, map_sum, map_smul]
  exact (adj.homEquiv_naturality_right_symm _ p).symm.trans
    (congrArg (adj.homEquiv _ G).symm h)

/-- Zero sections specify the zero coefficient map. -/
theorem coefficientMap_zero (F : RealSheaf Y) :
    coefficientMap F (fun _ : ι => 0) = 0 := by
  let adj := constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)
    isTerminalTop
  have h : ModuleCat.ofHom (Fintype.linearCombination ℝ (fun _ : ι => (0 :
      F.presheaf.obj (op ⊤)))) = 0 := by
    ext c
    simp [Fintype.linearCombination_apply]
  change (adj.homEquiv _ F).symm _ = 0
  rw [h]
  rw [Adjunction.homEquiv_counit]
  have : (constantSheaf (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)).IsLeftAdjoint :=
    adj.isLeftAdjoint
  rw [Functor.map_zero, zero_comp]

/-- The adjunction unit is the canonical constant coefficient section. -/
theorem constantSheaf_unit_top (V : ModuleCat.{0} ℝ) :
    ((constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ)
      isTerminalTop).unit.app V).hom = constSection (Y := Y) V := by
  ext v
  simp [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj, constSection]

/-- The coefficient map sends a constant coefficient to the specified linear
combination of sections. -/
theorem coefficientMap_constSection (F : RealSheaf Y)
    (s : ι → F.obj.obj (op ⊤)) (v : ι → ℝ) :
    appL (coefficientMap F s) ⊤ (constSection (ModuleCat.of ℝ (ι → ℝ)) v) =
      Fintype.linearCombination ℝ s v := by
  let adj := constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{0} ℝ) isTerminalTop
  have h := (adj.homEquiv _ F).apply_symm_apply
    (ModuleCat.ofHom (Fintype.linearCombination ℝ s))
  rw [Adjunction.homEquiv_unit] at h
  have hv := congrArg (fun f => f.hom v) h
  simpa [adj, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
    constSection, coefficientMap] using hv

/-- On stalks the coefficient map is exactly the frame map. -/
theorem coefficientMap_stalk (F : RealSheaf Y) (s : ι → F.obj.obj (op ⊤))
    (y : Y) (v : ι → ℝ) :
    stalkL (coefficientMap F s) y
        (germL (constSheaf (ModuleCat.of ℝ (ι → ℝ))) ⊤ y (Set.mem_univ y)
          (constSection (ModuleCat.of ℝ (ι → ℝ)) v)) =
      frameGerm F s y (Set.mem_univ y) v := by
  rw [stalkL_germ, coefficientMap_constSection]
  rfl

/-- An actual frame of global sections gives an actual coefficient isomorphism. -/
theorem coefficientMap_isIso_of_frame (F : RealSheaf Y)
    (s : ι → F.obj.obj (op ⊤)) (hs : IsFrame F ⊤ s) :
    IsIso (coefficientMap F s) := by
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro y
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hc := constSection_germ_bijective (ModuleCat.of ℝ (ι → ℝ)) y
  have hf := hs y (Set.mem_univ y)
  have heq : (frameGerm F s y (Set.mem_univ y) : _ → _) =
      (stalkL (coefficientMap F s) y : _ → _) ∘
        (germL (constSheaf (ModuleCat.of ℝ (ι → ℝ))) ⊤ y (Set.mem_univ y) ∘ₗ
          constSection (ModuleCat.of ℝ (ι → ℝ))) := by
    funext v
    exact (coefficientMap_stalk F s y v).symm
  rw [heq] at hf
  exact (Function.Bijective.of_comp_iff _ hc).mp hf

variable {X : TopCat.{0}}

/-- The open-image functor takes the whole open subspace back to its defining open. -/
theorem openInclusion_image_top (N : Opens X) :
    (openInclusion_isOpenEmbedding N).functor.obj ⊤ = N := by
  ext x
  change (∃ y : N, y ∈ (⊤ : Opens N) ∧ (y : X) = x) ↔ x ∈ N
  constructor
  · rintro ⟨y, _, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩

/-- Sections on an open set are global sections of the actual open restriction. -/
def restrictionTopIso (F : RealSheaf X) (N : Opens X) :
    ((coefficientRestriction ℝ N).obj F).obj.obj (op ⊤) ≅
      F.presheaf.obj (op N) :=
  F.presheaf.mapIso ((eqToIso (openInclusion_image_top N)).op.symm)

/-- Restriction to the whole open subspace commutes with a sheaf morphism. -/
theorem restrictionTopIso_naturality {F G : RealSheaf X} (p : F ⟶ G) (N : Opens X) :
    ((coefficientRestriction ℝ N).map p).hom.app (op ⊤) ≫
        (restrictionTopIso G N).hom =
      (restrictionTopIso F N).hom ≫ p.hom.app (op N) :=
  (p.hom.naturality _).symm

/-- A finite list of sections on `N` gives a constant-sheaf map on `N`. -/
def localCoefficientMap (F : RealSheaf X) (N : Opens X)
    (s : ι → F.presheaf.obj (op N)) :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of N)) (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ (ι → ℝ)) ⟶ (coefficientRestriction ℝ N).obj F :=
  coefficientMap _ (fun i => (restrictionTopIso F N).inv (s i))

/-- The local coefficient construction respects actual section identities. -/
theorem localCoefficientMap_comp {F G : RealSheaf X} (p : F ⟶ G) (N : Opens X)
    (s : ι → F.presheaf.obj (op N)) :
    localCoefficientMap F N s ≫ (coefficientRestriction ℝ N).map p =
      localCoefficientMap G N (fun i => appL p N (s i)) := by
  rw [localCoefficientMap, coefficientMap_comp]
  congr 1
  funext i
  apply (restrictionTopIso G N).toLinearEquiv.injective
  change (((coefficientRestriction ℝ N).map p).hom.app (op ⊤) ≫
      (restrictionTopIso G N).hom) ((restrictionTopIso F N).inv (s i)) = _
  rw [restrictionTopIso_naturality]
  simp only [ModuleCat.comp_apply, Iso.toLinearEquiv_apply, Iso.inv_hom_id_apply]

/-- The standard restriction stalk comparison, retaining its concrete germ map. -/
def restrictionStalkIso (F : RealSheaf X) (N : Opens X) (y : N) :
    TopCat.Presheaf.stalk ((coefficientRestriction ℝ N).obj F).obj y ≅
      TopCat.Presheaf.stalk F.obj y.val :=
  (AlgebraicGeometry.PresheafedSpace.mk X F.obj).restrictStalkIso
    (openInclusion_isOpenEmbedding N) y

/-- Global sections of a restriction have the same germ as the original section. -/
theorem restrictionTopIso_germ (F : RealSheaf X) (N : Opens X) (y : N) :
    TopCat.Presheaf.germ ((coefficientRestriction ℝ N).obj F).obj ⊤ y (Set.mem_univ y) ≫
        (restrictionStalkIso F N y).hom =
      (restrictionTopIso F N).hom ≫ TopCat.Presheaf.germ F.obj N y.val y.property := by
  have h₁ := AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ
    (AlgebraicGeometry.PresheafedSpace.mk X F.obj) (openInclusion_isOpenEmbedding N)
      ⊤ y (Set.mem_univ y)
  have h₂ := TopCat.Presheaf.germ_res F.obj
    (eqToHom (openInclusion_image_top N).symm) y.val y.property
  exact h₁.trans h₂.symm

/-- A frame on an open set is a frame of global sections of the actual restriction. -/
theorem localCoefficientMap_frame (F : RealSheaf X) (N : Opens X)
    (s : ι → F.obj.obj (op N)) (hs : IsFrame F N s) :
    IsFrame ((coefficientRestriction ℝ N).obj F) ⊤
      (fun i => (restrictionTopIso F N).inv (s i)) := by
  intro y _
  let e := restrictionStalkIso F N y
  have h (v : ι → ℝ) :
      e.hom (frameGerm ((coefficientRestriction ℝ N).obj F)
        (fun i => (restrictionTopIso F N).inv (s i)) y (Set.mem_univ y) v) =
      frameGerm F s y.val y.property v := by
    have hc : Fintype.linearCombination ℝ
        (fun i => (restrictionTopIso F N).inv (s i)) v =
        (restrictionTopIso F N).inv (Fintype.linearCombination ℝ s v) := by
      simp only [Fintype.linearCombination_apply, map_sum, map_smul]
    change e.hom
      ((TopCat.Presheaf.germ ((coefficientRestriction ℝ N).obj F).obj ⊤ y (Set.mem_univ y)).hom _) = _
    rw [hc]
    change (TopCat.Presheaf.germ ((coefficientRestriction ℝ N).obj F).obj ⊤ y (Set.mem_univ y) ≫ e.hom)
      ((restrictionTopIso F N).inv (Fintype.linearCombination ℝ s v)) = _
    rw [restrictionTopIso_germ]
    simp only [ModuleCat.comp_apply, Iso.inv_hom_id_apply]
    rfl
  have heq : (e.hom : _ → _) ∘
      (frameGerm ((coefficientRestriction ℝ N).obj F)
        (fun i => (restrictionTopIso F N).inv (s i)) y (Set.mem_univ y) : _ → _) =
      frameGerm F s y.val y.property := funext h
  have hb := hs y.val y.property
  rw [← heq] at hb
  exact Function.Bijective.of_comp_left hb e.toLinearEquiv.injective

/-- Actual frame sections on `N` induce an actual constant-sheaf isomorphism on `N`. -/
theorem localCoefficientMap_isIso_of_frame (F : RealSheaf X) (N : Opens X)
    (s : ι → F.obj.obj (op N)) (hs : IsFrame F N s) :
    IsIso (localCoefficientMap F N s) :=
  coefficientMap_isIso_of_frame _ _ (localCoefficientMap_frame F N s hs)

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
