-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/GlobalSections.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.Vanishing

/-!
# Degree-zero cohomology is global sections

`ε G : Γ(X, G) → H 0 X G` comes from the actual degree-zero derived unit; it is natural, an
isomorphism for compact-extending sheaves, and bijective for every sheaf on a compact
Hausdorff space. Consequently restriction of degree-zero classes onto a preconnected subset
is surjective (`H0_res_surjective`).
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

local instance dimDerivedChoice₁₀ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushAdditive₁₀ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

variable {X : TopCat.{0}}

/-- The map of degree-zero single complexes induced by a sheaf map. -/
def singlePlusMap {A B : RealSheaf X} (φ : A ⟶ B) : singlePlusObject X A ⟶ singlePlusObject X B :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor (RealSheaf X) 0).map φ)

theorem singlePlusComparison_naturality {A B : RealSheaf X} (φ : A ⟶ B) :
    DerivedCategory.Plus.Q.map (singlePlusMap φ) ≫ (singlePlusComparison X B).hom =
      (singlePlusComparison X A).hom ≫ (DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map φ := by
  apply DerivedCategory.Plus.ι.map_injective
  have h₁ := (DerivedCategory.Plus.QCompιIso (RealSheaf X)).hom.naturality (singlePlusMap φ)
  have h₂ := (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).inv.naturality φ
  have e : ∀ C : RealSheaf X, DerivedCategory.Plus.ι.map (singlePlusComparison X C).hom =
      (DerivedCategory.Plus.QCompιIso (RealSheaf X)).hom.app (singlePlusObject X C) ≫
        (DerivedCategory.Plus.singleFunctorιIso (RealSheaf X) 0).inv.app C := fun C => by
    simp only [singlePlusComparison, CategoryTheory.Functor.preimageIso_hom,
      CategoryTheory.Functor.map_preimage]
    rfl
  have hQ : DerivedCategory.Q.map (singlePlusMap φ).hom =
      (DerivedCategory.singleFunctor (RealSheaf X) 0).map φ := rfl
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, e, e]
  dsimp at h₁ h₂ ⊢
  erw [reassoc_of% h₁, hQ, h₂]

theorem mapSingleComparison_naturality {Y : TopCat.{0}} (f : X ⟶ Y) {A B : RealSheaf X}
    (φ : A ⟶ B) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).mapCochainComplexPlus.map (singlePlusMap φ) ≫
      (mapSingleComparison f B).hom =
      (mapSingleComparison f A).hom ≫
        singlePlusMap ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).map φ) := by
  apply (CochainComplex.Plus.ι (RealSheaf Y)).map_injective
  have h := (HomologicalComplex.singleMapHomologicalComplex
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f) (ComplexShape.up ℤ) 0).hom.naturality φ
  have e : ∀ C : RealSheaf X, (CochainComplex.Plus.ι (RealSheaf Y)).map
      (mapSingleComparison f C).hom =
      (HomologicalComplex.singleMapHomologicalComplex
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f) (ComplexShape.up ℤ) 0).hom.app C := fun C => by
    exact (CochainComplex.Plus.ι (RealSheaf Y)).map_preimage _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, e, e]
  exact h

/-- Naturality of the canonical degree-zero derived unit. -/
theorem singlePushUnit_naturality {Y : TopCat.{0}} (f : X ⟶ Y) {A B : RealSheaf X} (φ : A ⟶ B) :
    (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).map φ) ≫ singlePushUnit f B =
      singlePushUnit f A ≫
        (derivedPush f).map ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map φ) := by
  have h₁ := singlePlusComparison_naturality (X := Y)
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).map φ)
  have h₂ := mapSingleComparison_naturality f φ
  have h₃ := (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlusUnit.naturality
    (singlePlusMap φ)
  have h₄ := singlePlusComparison_naturality φ
  have h₁' : (DerivedCategory.Plus.singleFunctor (RealSheaf Y) 0).map
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).map φ) ≫ (singlePlusComparison Y _).inv =
      (singlePlusComparison Y _).inv ≫ DerivedCategory.Plus.Q.map (singlePlusMap
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).map φ)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have h₂' : DerivedCategory.Plus.Q.map (singlePlusMap
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).map φ)) ≫
      DerivedCategory.Plus.Q.map (mapSingleComparison f B).inv =
      DerivedCategory.Plus.Q.map (mapSingleComparison f A).inv ≫
        DerivedCategory.Plus.Q.map
          ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).mapCochainComplexPlus.map
            (singlePlusMap φ)) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  dsimp at h₃
  simp only [singlePushUnit, Category.assoc]
  unfold derivedPush
  have h₃' : DerivedCategory.Plus.Q.map
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).mapCochainComplexPlus.map (singlePlusMap φ)) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlusUnit.app
        (singlePlusObject X B) =
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlusUnit.app
        (singlePlusObject X A) ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (singlePlusMap φ)) :=
    h₃
  rw [reassoc_of% h₁', reassoc_of% h₂', reassoc_of% h₃']
  have h₅ : (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (singlePlusMap φ)) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlus.map
        (singlePlusComparison X B).hom =
      (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlus.map
        (singlePlusComparison X A).hom ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).map φ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h₄]
  rw [h₅, Category.assoc]

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

local instance dimDerivedChoice₁₁ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushAdditive₁₁ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

variable {X : TopCat.{0}}

/-- Global sections pushed to the point. -/
abbrev Pt (X : TopCat.{0}) : RealSheaf X ⥤ RealSheaf pt :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (toPt X)

/-- The canonical map from global sections (on the point) to degree-zero cohomology. -/
def ε (G : RealSheaf X) : ptStalk.obj ((Pt X).obj G) ⟶ (H 0 X).obj G :=
  ptStalk.map ((plusSingleHomologyIso (RealSheaf pt)).inv.app ((Pt X).obj G) ≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).map (singlePushUnit (toPt X) G))

theorem H_map_eq (q : ℤ) {G G' : RealSheaf X} (φ : G ⟶ G') :
    (H q X).map φ = ptStalk.map ((DerivedCategory.Plus.homologyFunctor (RealSheaf pt) q).map
      ((RΓ X).map φ)) := rfl

theorem ε_aux {G G' : RealSheaf X} (φ : G ⟶ G') :
    (Pt X).map φ ≫ ((plusSingleHomologyIso (RealSheaf pt)).inv.app ((Pt X).obj G') ≫
      (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).map (singlePushUnit (toPt X) G')) =
    ((plusSingleHomologyIso (RealSheaf pt)).inv.app ((Pt X).obj G) ≫
      (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).map (singlePushUnit (toPt X) G)) ≫
      (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).map ((RΓ X).map φ) := by
  have h₁ := (plusSingleHomologyIso (RealSheaf pt)).inv.naturality ((Pt X).map φ)
  have h₂ := singlePushUnit_naturality (toPt X) φ
  have h₂' := congrArg (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).map h₂
  simp only [CategoryTheory.Functor.map_comp] at h₂'
  simp only [Category.assoc]
  erw [reassoc_of% h₁, h₂']
  rfl

theorem ε_naturality {G G' : RealSheaf X} (φ : G ⟶ G') :
    ptStalk.map ((Pt X).map φ) ≫ ε G' = ε G ≫ (H 0 X).map φ := by
  exact (ptStalk.map_comp _ _).symm.trans ((congrArg ptStalk.map (ε_aux φ)).trans
    (ptStalk.map_comp _ _))

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

local instance dimDerivedChoice₁₂ (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X

local instance pushAdditive₁₂ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

theorem singlePushUnit_isIso_of_compactExtension (G : RealSheaf X)
    (hG : HasCompactSectionExtension G) : IsIso (singlePushUnit (toPt X) G) := by
  have hcl : IsClosedMap (toPt X) := (toPt X).hom.continuous.isClosedMap
  have hfib : ∀ y : pt, IsCompact ((toPt X) ⁻¹' {y}) := fun _ => isCompact_univ.of_isClosed_subset
    (isClosed_singleton.preimage (toPt X).hom.continuous) (Set.subset_univ _)
  have hterm : ∀ n : ℤ, HasCompactSectionExtension ((singlePlusObject X G).obj.X n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      exact hasCompactSectionExtension_of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 G).symm hG
    · exact hasCompactSectionExtension_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 G n hn)
  have hiso := closed_compact_rightDerivedFunctorPlusUnit_isIso (K := ℝ) (toPt X) hcl hfib
    (singlePlusObject X G) hterm
  unfold singlePushUnit
  have i1 : IsIso (singlePlusComparison pt ((TopCat.Sheaf.pushforward (ModuleCat ℝ) (toPt X)).obj G)).inv :=
    inferInstance
  have i2 : IsIso (DerivedCategory.Plus.Q.map (mapSingleComparison (toPt X) G).inv) := inferInstance
  have i4 : IsIso ((derivedPush (toPt X)).map (singlePlusComparison X G).hom) := inferInstance
  exact IsIso.comp_isIso' i1 (IsIso.comp_isIso' i2 (IsIso.comp_isIso' hiso i4))

theorem ε_isIso_of_compactExtension (G : RealSheaf X) (hG : HasCompactSectionExtension G) :
    IsIso (ε G) := by
  have h := singlePushUnit_isIso_of_compactExtension G hG
  let e := ptStalk.mapIso (((plusSingleHomologyIso (RealSheaf pt)).app ((Pt X).obj G)).symm ≪≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf pt) 0).mapIso
      (@asIso _ _ _ _ (singlePushUnit (toPt X) G) h))
  exact (inferInstance : IsIso e.hom)

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}}

theorem ε_apply_naturality {G G' : RealSheaf X} (φ : G ⟶ G') (x : ptStalk.obj ((Pt X).obj G)) :
    ε G' (ptStalk.map ((Pt X).map φ) x) = (H 0 X).map φ (ε G x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ε_naturality]

local instance pushAdditive₁₃ {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) f).Additive := ⟨rfl⟩

/-- Global sections followed by the point stalk are left exact. -/
theorem ptPt_leftExact {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact) :
    (S.map (Pt X ⋙ ptStalk)).Exact ∧ Mono ((Pt X ⋙ ptStalk).map S.f) := by
  have : PreservesFiniteLimits (Pt X ⋙ ptStalk) := inferInstance
  exact ((Functor.preservesFiniteLimits_tfae (Pt X ⋙ ptStalk)).out 2 4 rfl rfl).mpr this S
    ⟨hS.exact, hS.mono_f⟩

variable [CompactSpace X] [T2Space X]

theorem ε_injective_of_ses {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact)
    (hJ : HasCompactSectionExtension S.X₂) : Function.Injective (ε S.X₁) := by
  have hJ' : IsIso (ε S.X₂) := ε_isIso_of_compactExtension _ hJ
  have hmono := (ptPt_leftExact hS).2
  rw [ModuleCat.mono_iff_injective] at hmono
  intro x y hxy
  apply hmono
  apply (ConcreteCategory.bijective_of_isIso (ε S.X₂)).1
  change ε S.X₂ (ptStalk.map ((Pt X).map S.f) x) = ε S.X₂ (ptStalk.map ((Pt X).map S.f) y)
  rw [ε_apply_naturality, ε_apply_naturality, hxy]

theorem ε_injective (G : RealSheaf X) : Function.Injective (ε G) := by
  have := ε_injective_of_ses (hullSC_shortExact G) (hull_compactExtension G)
  simp only [hullSC] at this
  convert this using 2

theorem ε_surjective_of_ses {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact)
    (hJ : HasCompactSectionExtension S.X₂) : Function.Surjective (ε S.X₁) := by
  intro y
  have hJ' : IsIso (ε S.X₂) := ε_isIso_of_compactExtension _ hJ
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso (ε S.X₂)).2 ((H 0 X).map S.f y)
  have hs0 : ptStalk.map ((Pt X).map S.g) s = 0 := by
    apply ε_injective
    rw [ε_apply_naturality, hs, map_zero]
    exact H_comp_zero 0 y
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1 (ptPt_leftExact hS).1 s hs0
  refine ⟨t, H0_injective hS ?_⟩
  have ht' : ptStalk.map ((Pt X).map S.f) t = s := ht
  rw [← ε_apply_naturality, ht', hs]

theorem ε_bijective (G : RealSheaf X) : Function.Bijective (ε G) := by
  have := ε_surjective_of_ses (hullSC_shortExact G) (hull_compactExtension G)
  simp only [hullSC] at this
  exact ⟨ε_injective G, this⟩

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

theorem pt_opens_eq_top {U : Opens pt} (h : (PUnit.unit : pt) ∈ U) : U = ⊤ := by
  ext x; cases x; simp [h]

/-- On the point, the germ from the top open is bijective. -/
theorem germ_top_bijective (F : TopCat.Presheaf (ModuleCat.{0} ℝ) pt) :
    Function.Bijective (TopCat.Presheaf.germ F ⊤ (PUnit.unit : pt) trivial) := by
  constructor
  · intro s t hst
    obtain ⟨W, hW, iU, iV, he⟩ := TopCat.Presheaf.germ_eq F (U := ⊤) (V := ⊤) (PUnit.unit : pt)
      trivial trivial s t hst
    have hW' := pt_opens_eq_top hW
    subst hW'
    have h1 : iU = 𝟙 _ := Subsingleton.elim _ _
    have h2 : iV = 𝟙 _ := Subsingleton.elim _ _
    subst h1; subst h2
    simpa using he
  · intro g
    obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F g
    have hU' := pt_opens_eq_top hU
    subst hU'
    exact ⟨s, rfl⟩

variable {X : TopCat.{0}}

/-- Global sections, read on the point. -/
def secPt (G : RealSheaf X) : G.obj.obj (op ⊤) →ₗ[ℝ] ptStalk.obj ((Pt X).obj G) :=
  (TopCat.Presheaf.germ ((Pt X).obj G).obj ⊤ (PUnit.unit : pt) trivial).hom

theorem secPt_bijective (G : RealSheaf X) : Function.Bijective (secPt G) :=
  germ_top_bijective ((Pt X).obj G).obj

theorem secPt_naturality {G G' : RealSheaf X} (φ : G ⟶ G') (s : G.obj.obj (op ⊤)) :
    ptStalk.map ((Pt X).map φ) (secPt G s) = secPt G' (φ.hom.app (op ⊤) s) := by
  have := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ (PUnit.unit : pt) trivial
    ((Pt X).map φ).hom s
  exact this

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

/-- Every degree-zero class comes from a global section. -/
theorem H0_eq_ε (G : RealSheaf X) (y : (H 0 X).obj G) :
    ∃ s : G.obj.obj (op ⊤), ε G (secPt G s) = y := by
  obtain ⟨u, rfl⟩ := (ε_bijective G).2 y
  obtain ⟨s, rfl⟩ := (secPt_bijective G).2 u
  exact ⟨s, rfl⟩

omit [CompactSpace X] [T2Space X] in
theorem preconnected_pre_top {Z : Set X} (hZ : IsPreconnected Z) :
    PreconnectedSpace (Pre Z ⊤) := by
  have : PreconnectedSpace Z := Subtype.preconnectedSpace hZ
  let e : Pre Z ⊤ ≃ₜ Z :=
    { toFun := fun w => w.1
      invFun := fun z => ⟨z, trivial⟩
      left_inv := fun w => rfl
      right_inv := fun z => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous

/-- Restriction of degree-zero classes onto a preconnected subset is surjective. -/
theorem H0_res_surjective {Z Z' : Set X} (h : Z' ⊆ Z) (hZ' : IsPreconnected Z') :
    Function.Surjective ((H 0 X).map (res h)) := by
  intro y
  obtain ⟨f, rfl⟩ := H0_eq_ε (L Z') y
  by_cases hne : Nonempty (Pre Z' ⊤)
  · obtain ⟨w₀⟩ := hne
    have : PreconnectedSpace (Pre Z' ⊤) := preconnected_pre_top hZ'
    let c := lc f w₀
    let g : sec (L Z) ⊤ := ofLC (LocallyConstant.const _ c)
    have hg : secMap (res h) ⊤ g = f := by
      apply lc_injective
      ext w
      exact (IsLocallyConstant.apply_eq_of_preconnectedSpace (lc f).isLocallyConstant w w₀).symm
    refine ⟨ε (L Z) (secPt (L Z) g), ?_⟩
    rw [← ε_apply_naturality, secPt_naturality]
    congr 2
  · have hf : f = 0 := by
      apply lc_injective
      ext w
      exact absurd ⟨w⟩ hne
    refine ⟨0, ?_⟩
    rw [map_zero, hf, map_zero, map_zero]

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
