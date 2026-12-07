import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Obl.hs304_verdier_core_stability.ClosedSheaves

set_option autoImplicit false

/-!
# Locally constant functions vanishing on a closed set

For a closed subset `Z` of a space `Y`, the locally constant real functions
vanishing on `Z` form a subsheaf of the locally constant sheaf. Restriction of
functions to `Z` makes it the kernel term of a short exact sequence ending in
the closed direct image of the locally constant sheaf of `Z`.
-/

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

variable {Y : TopCat.{0}} (Z : Set Y)

/-- Locally constant real functions vanishing on `Z`, as a local predicate. -/
def vanishingPredicate : TopCat.LocalPredicate (fun _ : Y => ℝ) where
  pred {U} f := IsLocallyConstant f ∧ ∀ x : U, x.1 ∈ Z → f x = 0
  res i f hf := ⟨hf.1.comp_continuous (Opens.isOpenEmbedding_of_le i.le).continuous,
    fun x hx => hf.2 _ hx⟩
  locality {U} f h := by
    refine ⟨(locallyConstantLocalPredicate ℝ Y).locality f (fun x => ?_), fun x hx => ?_⟩
    · obtain ⟨V, hxV, i, hi⟩ := h x
      exact ⟨V, hxV, i, hi.1⟩
    · obtain ⟨V, hxV, i, hi⟩ := h x
      exact hi.2 ⟨x.1, hxV⟩ hx

/-- The locally constant functions on `U` vanishing on `Z`. -/
def vanishingSubmodule (U : Opens Y) : Submodule ℝ (LocallyConstant U ℝ) where
  carrier := {f | ∀ x : U, x.1 ∈ Z → f x = 0}
  add_mem' {f g} hf hg x hx := by
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  zero_mem' x _ := rfl
  smul_mem' c f hf x hx := by
    change c • f x = 0
    rw [hf x hx, smul_zero]

/-- Restriction of vanishing functions along an inclusion of opens. -/
def vanishingRestrict {U V : Opens Y} (i : U ⟶ V) :
    vanishingSubmodule Z V →ₗ[ℝ] vanishingSubmodule Z U :=
  ((LocallyConstant.comapₗ ℝ ⟨fun x : U => (⟨x.1, i.le x.2⟩ : V),
    (Opens.isOpenEmbedding_of_le i.le).continuous⟩).comp (vanishingSubmodule Z V).subtype).codRestrict
    (vanishingSubmodule Z U) (fun f x hx => f.2 ⟨x.1, i.le x.2⟩ hx)

/-- The presheaf of locally constant functions vanishing on `Z`. -/
def vanishingPresheaf : TopCat.Presheaf (ModuleCat.{0} ℝ) Y where
  obj U := ModuleCat.of ℝ (vanishingSubmodule Z U.unop)
  map i := ModuleCat.ofHom (vanishingRestrict Z i.unop)
  map_id U := by ext f x; rfl
  map_comp i j := by ext f x; rfl

/-- The underlying type-valued presheaf is the subpresheaf of the local predicate. -/
def vanishingPresheafForgetIso :
    vanishingPresheaf Z ⋙ forget (ModuleCat ℝ) ≅
      TopCat.subpresheafToTypes (vanishingPredicate Z).toPrelocalPredicate :=
  NatIso.ofComponents (fun U =>
    { hom := ↾fun f => ⟨(show vanishingSubmodule Z U.unop from f).1.toFun,
        (show vanishingSubmodule Z U.unop from f).1.isLocallyConstant,
        (show vanishingSubmodule Z U.unop from f).2⟩
      inv := ↾fun f => (⟨⟨f.1, f.2.1⟩, f.2.2⟩ : vanishingSubmodule Z U.unop)
      hom_inv_id := by ext f; rfl
      inv_hom_id := by ext f; rfl })
    (by intro U V i; ext f; rfl)

theorem vanishingPresheaf_isSheaf : (vanishingPresheaf Z).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat ℝ)) (vanishingPresheaf Z)).mpr
  exact TopCat.Presheaf.isSheaf_of_iso (vanishingPresheafForgetIso Z).symm
    (TopCat.subpresheafToTypes.isSheaf (vanishingPredicate Z))

/-- The sheaf of locally constant functions vanishing on `Z`. -/
def vanishingSheaf : RealSheaf Y := ⟨vanishingPresheaf Z, vanishingPresheaf_isSheaf Z⟩

/-- Inclusion of the vanishing functions into all locally constant functions. -/
def vanishingInclusion : vanishingSheaf Z ⟶ locallyConstantModuleSheaf ℝ Y :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (vanishingSubmodule Z U.unop).subtype
      naturality := by intros; rfl }

variable {Z}

/-- The preimage of an open set under the closed inclusion maps into the open set. -/
def closedPreimageMap (hZ : IsClosed Z) (U : Opens Y) :
    C((Opens.map (TopCat.closedIncl hZ)).obj U, U) :=
  ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩

/-- Restriction of locally constant functions to the closed subset. -/
def closedRestriction (hZ : IsClosed Z) :
    locallyConstantModuleSheaf ℝ Y ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
      (TopCat.closedIncl hZ)).obj (locallyConstantModuleSheaf ℝ (TopCat.of Z)) :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom (LocallyConstant.comapₗ ℝ (closedPreimageMap hZ U.unop))
      naturality := by intros; rfl }

theorem vanishingInclusion_closedRestriction (hZ : IsClosed Z) :
    vanishingInclusion Z ≫ closedRestriction hZ = 0 := by
  apply ObjectProperty.hom_ext
  ext U f
  apply LocallyConstant.ext
  intro x
  exact f.2 ⟨x.1.1, x.2⟩ x.1.2

/-- Vanishing functions, all locally constant functions, and their restrictions to `Z`. -/
def vanishingShortComplex (hZ : IsClosed Z) : ShortComplex (RealSheaf Y) :=
  ShortComplex.mk (vanishingInclusion Z) (closedRestriction hZ)
    (vanishingInclusion_closedRestriction hZ)

theorem vanishingInclusion_mono : Mono (vanishingInclusion Z) := by
  apply (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).mpr
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro U
  exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

/-- Restriction to a closed subset is locally surjective: near a point of `Z`
a locally constant function on `Z` is constant, and away from `Z` there is nothing
to lift. -/
theorem closedRestriction_isLocallySurjective (hZ : IsClosed Z) :
    TopCat.Presheaf.IsLocallySurjective (closedRestriction hZ).hom := by
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  intro U t x hxU
  by_cases hx : x ∈ Z
  · let P : Opens (TopCat.of Z) := (Opens.map (TopCat.closedIncl hZ)).obj U
    let t' : LocallyConstant P ℝ := t
    let c : ℝ := t' ⟨⟨x, hx⟩, hxU⟩
    have hS : IsOpen ((Subtype.val : P → TopCat.of Z) '' (t' ⁻¹' {c})) :=
      P.isOpen.isOpenMap_subtype_val _ (t'.isLocallyConstant.isOpen_fiber c)
    obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.mp hS
    let V : Opens Y := U ⊓ ⟨O, hO⟩
    have hxO : x ∈ O := by
      have : (⟨x, hx⟩ : TopCat.of Z) ∈ (Subtype.val : P → TopCat.of Z) '' (t' ⁻¹' {c}) :=
        ⟨⟨⟨x, hx⟩, hxU⟩, rfl, rfl⟩
      rw [← hOS] at this
      exact this
    refine ⟨V, inf_le_left, ⟨LocallyConstant.const _ c, ?_⟩, ⟨hxU, hxO⟩⟩
    apply LocallyConstant.ext
    intro w
    have hw : (w.1 : TopCat.of Z) ∈ (Subtype.val : P → TopCat.of Z) '' (t' ⁻¹' {c}) := by
      rw [← hOS]
      exact w.2.2
    obtain ⟨w', hw', hww'⟩ := hw
    change c = t' ⟨w.1, w.2.1⟩
    have : w' = ⟨w.1, w.2.1⟩ := Subtype.ext hww'
    rw [← this]
    exact hw'.symm
  · let V : Opens Y := U ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
    refine ⟨V, inf_le_left, ⟨0, ?_⟩, ⟨hxU, hx⟩⟩
    apply LocallyConstant.ext
    intro w
    exact absurd w.1.2 w.2.2

theorem closedRestriction_epi (hZ : IsClosed Z) : Epi (closedRestriction hZ) :=
  (TopCat.Sheaf.isLocallySurjective_iff_epi (closedRestriction hZ)).mp
    (closedRestriction_isLocallySurjective hZ)

theorem vanishingShortComplex_exact (hZ : IsClosed Z) : (vanishingShortComplex hZ).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  rw [ShortComplex.moduleCat_exact_iff]
  intro s hs
  obtain ⟨U, hxU, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq (locallyConstantModuleSheaf ℝ Y).obj s
  let G := ((TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ) (TopCat.closedIncl hZ)).obj
    (locallyConstantModuleSheaf ℝ (TopCat.of Z))).obj
  change (TopCat.Presheaf.stalkFunctor _ x).map (closedRestriction hZ).hom
    (TopCat.Presheaf.germ (locallyConstantModuleSheaf ℝ Y).obj U x hxU f) = 0 at hs
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hs
  have h0 : TopCat.Presheaf.germ G U x hxU ((closedRestriction hZ).hom.app (op U) f) =
      TopCat.Presheaf.germ G U x hxU 0 := by
    rw [map_zero]
    exact hs
  obtain ⟨W, hxW, iU, iU', heq⟩ := TopCat.Presheaf.germ_eq G x hxU hxU _ _ h0
  rw [map_zero] at heq
  let fW : LocallyConstant W ℝ := (locallyConstantModuleSheaf ℝ Y).obj.map iU.op f
  have hfW : fW ∈ vanishingSubmodule Z W := by
    intro w hw
    have := congrArg (fun φ : LocallyConstant ((Opens.map (TopCat.closedIncl hZ)).obj W) ℝ =>
      φ ⟨⟨w.1, hw⟩, w.2⟩) heq
    exact this
  refine ⟨TopCat.Presheaf.germ (vanishingSheaf Z).obj W x hxW ⟨fW, hfW⟩, ?_⟩
  change (TopCat.Presheaf.stalkFunctor _ x).map (vanishingInclusion Z).hom
    (TopCat.Presheaf.germ (vanishingSheaf Z).obj W x hxW ⟨fW, hfW⟩) = _
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact TopCat.Presheaf.germ_res_apply _ iU x hxW f

theorem vanishingShortComplex_shortExact (hZ : IsClosed Z) :
    (vanishingShortComplex hZ).ShortExact where
  exact := vanishingShortComplex_exact hZ
  mono_f := vanishingInclusion_mono
  epi_g := closedRestriction_epi hZ

section Triangles

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X

variable {X : TopCat.{0}}

/-- An ambient property is detected through the inclusion into the full derived category. -/
theorem plus_prop_of_map_prop (P : ObjectProperty (Ambient X)) [P.IsClosedUnderIsomorphisms]
    (A : Ambient X) (h : (P.map DerivedCategory.Plus.ι) (DerivedCategory.Plus.ι.obj A)) :
    P A := by
  obtain ⟨B, hB, ⟨e⟩⟩ := h
  exact P.prop_of_iso (DerivedCategory.Plus.ι.preimageIso e) hB

/-- Degree-zero objects of a short exact sequence: the first term from the other two. -/
theorem single_prop_of_shortExact₁ (P : ObjectProperty (Ambient X)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact)
    (h₂ : P ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₂))
    (h₃ : P ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₃)) :
    P ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₁) := by
  apply plus_prop_of_map_prop
  exact (P.map DerivedCategory.Plus.ι).ext_of_isTriangulatedClosed₁ _
    hS.singleTriangle_distinguished ⟨_, h₂, ⟨Iso.refl _⟩⟩ ⟨_, h₃, ⟨Iso.refl _⟩⟩

/-- Degree-zero objects of a short exact sequence: the middle term from the other two. -/
theorem single_prop_of_shortExact₂ (P : ObjectProperty (Ambient X)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] {S : ShortComplex (RealSheaf X)} (hS : S.ShortExact)
    (h₁ : P ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₁))
    (h₃ : P ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₃)) :
    P ((DerivedCategory.Plus.singleFunctor (RealSheaf X) 0).obj S.X₂) := by
  apply plus_prop_of_map_prop
  exact (P.map DerivedCategory.Plus.ι).ext_of_isTriangulatedClosed₂ _
    hS.singleTriangle_distinguished ⟨_, h₁, ⟨Iso.refl _⟩⟩ ⟨_, h₃, ⟨Iso.refl _⟩⟩

end Triangles

end

end Submission.Obl.hs304_verdier_core_stability
