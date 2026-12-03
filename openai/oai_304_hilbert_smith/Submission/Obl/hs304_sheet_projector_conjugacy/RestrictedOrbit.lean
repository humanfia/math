import Submission.Obl.hs304_sheet_projector_conjugacy.ProjectorReindex
import Submission.Obl.hs304_sheet_projector_conjugacy.CharacterIndex
import Submission.Obl.hs304_sheet_projector_conjugacy.SheetMultiplier
import Submission.Lib.HS304TestTopology.OpenRestriction

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sheet_projector_conjugacy

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304TestTopology
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

local instance restrictionAdditive {K : Type} [Ring K] {Y : TopCat.{0}} (U : Opens Y) :
    (coefficientRestriction K U).Additive := ⟨by intros; rfl⟩

local instance restrictionLinear {K : Type} [Field K] {Y : TopCat.{0}} (U : Opens Y) :
    (coefficientRestriction K U).Linear K := ⟨by intros; rfl⟩

/-- The explicit restriction is the usual left-adjoint sheaf pullback. -/
theorem restrictionPreservesColimits {K : Type} [Field K]
    {Y : TopCat.{0}} (U : Opens Y) : PreservesColimits (coefficientRestriction K U) := by
  letI : PreservesColimitsOfSize.{0, 0}
      (TopCat.Sheaf.pullback (ModuleCat.{0} K) (openInclusion U)) :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} K)
      (openInclusion U)).leftAdjoint_preservesColimits
  exact preservesColimits_of_natIso
    ((openInclusion_isOpenEmbedding U).sheafPullbackIso (ModuleCat.{0} K))

/-- Multiplication on the complex coefficient sheaf, before restriction of
scalars. Its underlying real operation is the usual circle multiplier. -/
def complexCoefficientMultiplier (X : TopCat.{0}) (β : LocallyConstant X Circle) :
    (Submission.Lib.HS304CoefficientSheaf.locallyConstantModuleSheaf ℂ ℂ X) ≅
      Submission.Lib.HS304CoefficientSheaf.locallyConstantModuleSheaf ℂ ℂ X := by
  let η : (Submission.Lib.HS304CoefficientSheaf.locallyConstantModulePresheaf ℂ ℂ X) ≅
      Submission.Lib.HS304CoefficientSheaf.locallyConstantModulePresheaf ℂ ℂ X :=
    NatIso.ofComponents
      (fun O => (Submission.Lib.HS304Characters.circleMultiplyLinear
        (β.comap ⟨Subtype.val, continuous_subtype_val⟩)).toModuleIso)
      (by intro O P i; ext s x; rfl)
  exact (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X)
    (ModuleCat.{0} ℂ)).preimageIso η

/-- An actual complex multiplier on the restriction of the original direct
image sheaf. The label only has to exist over the selected open set. -/
def restrictedCoefficientMultiplier {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (β : LocallyConstant (q ⁻¹' (U : Set Y)) Circle) :
    (coefficientRestriction ℂ U).obj
        (Submission.Lib.HS304CoefficientSheaf.locallyConstantPushforward ℂ ℂ q) ≅
      (coefficientRestriction ℂ U).obj
        (Submission.Lib.HS304CoefficientSheaf.locallyConstantPushforward ℂ ℂ q) :=
  locallyConstantPushforwardRestrictionIso ℂ ℂ q U ≪≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (restrictedProjection q U)).mapIso
      (complexCoefficientMultiplier (TopCat.of (q ⁻¹' (U : Set Y))) β) ≪≫
    (locallyConstantPushforwardRestrictionIso ℂ ℂ q U).symm

/-- A point of a section domain over `U` lies in the region where the
multiplier is defined. -/
def sectionRegionPoint {X Y : TopCat.{0}} (q : X ⟶ Y) (U : Opens Y)
    (O : Opens (TopCat.of U))
    (x : q ⁻¹' ((openInclusion_isOpenEmbedding U).functor.obj O : Set Y)) :
    q ⁻¹' (U : Set Y) :=
  ⟨x.1, by
    obtain ⟨y, hy, he⟩ := x.2
    change (y : Y) = q x.1 at he
    change q x.1 ∈ U
    rw [← he]
    exact y.2⟩

/-- The comparison fixes the multiplier pointwise on the original section
domains, rather than only giving an abstract coefficient isomorphism. -/
theorem restrictedCoefficientMultiplier_apply {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) (β : LocallyConstant (q ⁻¹' (U : Set Y)) Circle)
    (O : Opens (TopCat.of U))
    (s : LocallyConstant
      (q ⁻¹' ((openInclusion_isOpenEmbedding U).functor.obj O : Set Y)) ℂ)
    (x : q ⁻¹' ((openInclusion_isOpenEmbedding U).functor.obj O : Set Y)) :
    (show LocallyConstant
      (q ⁻¹' ((openInclusion_isOpenEmbedding U).functor.obj O : Set Y)) ℂ from
      ((restrictedCoefficientMultiplier q U β).hom.hom.app (op O)).hom s) x =
      (β (sectionRegionPoint q U O x) : ℂ) * s x := rfl

/-- The inverse-generator equation for a multiplier on a restricted
direct image is an actual equality of sheaf morphisms. -/
theorem restrictedCoefficientMultiplier_twist {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) (h : C(X, X)) (hq : ∀ x : X, q (h x) = q x)
    (β : LocallyConstant (q ⁻¹' (U : Set Y)) Circle) (δ : Circle)
    (hβ : ∀ x : q ⁻¹' (U : Set Y),
      β (restrictedUpstairsMap q U h hq x) = δ * β x) :
    (restrictedCoefficientMultiplier q U β).hom ≫
        (coefficientRestriction ℂ U).map
          (Submission.Lib.HS304CoefficientSheaf.complexTranslation q h hq) =
      (δ : ℂ) • ((coefficientRestriction ℂ U).map
          (Submission.Lib.HS304CoefficientSheaf.complexTranslation q h hq) ≫
        (restrictedCoefficientMultiplier q U β).hom) := by
  apply (TopCat.Sheaf.forget (ModuleCat.{0} ℂ) (TopCat.of U)).map_injective
  ext O s
  change LocallyConstant
    (q ⁻¹' ((openInclusion_isOpenEmbedding U).functor.obj O : Set Y)) ℂ at s
  apply LocallyConstant.ext
  intro x
  let hx : q ⁻¹' ((openInclusion_isOpenEmbedding U).functor.obj O : Set Y) :=
    ⟨h x.1, by
      change q (h x.1) ∈ ((openInclusion_isOpenEmbedding U).functor.obj O : Set Y)
      rw [hq]
      exact x.2⟩
  change (β (sectionRegionPoint q U O hx) : ℂ) * s hx =
    (δ : ℂ) * ((β (sectionRegionPoint q U O x) : ℂ) * s hx)
  have he : sectionRegionPoint q U O hx =
      restrictedUpstairsMap q U h hq (sectionRegionPoint q U O x) := Subtype.ext rfl
  rw [he, hβ, Circle.coe_mul, mul_assoc]

local instance restrictionLimits {K : Type} [Ring K] {Y : TopCat.{0}} (U : Opens Y) :
    PreservesLimitsOfSize.{0, 0} (coefficientRestriction K U) :=
  coefficientRestriction_preservesLimits K U

/-- The twisted generator square restricts to actual maps on each
restricted eigensheaf, without choosing any decomposition of a section. -/
def restrictionShiftedEigenMap {Y : TopCat.{0}} (U : Opens Y)
    (F : Y.Sheaf (ModuleCat.{0} ℂ)) (T : F ⟶ F) (δ : ℂ)
    (f : (coefficientRestriction ℂ U).obj F ⟶ (coefficientRestriction ℂ U).obj F)
    (hf : f ≫ (coefficientRestriction ℂ U).map T =
      δ • ((coefficientRestriction ℂ U).map T ≫ f)) (a : ℂ) :
    (coefficientRestriction ℂ U).obj (eigenSheaf F T a) ⟶
      (coefficientRestriction ℂ U).obj (eigenSheaf F T (δ * a)) := by
  let R := coefficientRestriction ℂ U
  have hι : R.map (eigenSheafι F T a) ≫ R.map T = a • R.map (eigenSheafι F T a) := by
    have h : eigenSheafι F T a ≫ T = a • eigenSheafι F T a := by
      have hk := kernel.condition (T - a • 𝟙 F)
      simpa only [eigenSheafι, Preadditive.comp_sub, Linear.comp_smul,
        Category.comp_id, sub_eq_zero] using hk
    rw [← R.map_comp, h, Functor.map_smul]
  exact kernel.lift (R.map (T - (δ * a) • 𝟙 F)) (R.map (eigenSheafι F T a) ≫ f) (by
      rw [Functor.map_sub, Functor.map_smul, R.map_id,
        Preadditive.comp_sub, Category.assoc, hf, Linear.comp_smul,
        ← Category.assoc, hι, Linear.smul_comp, smul_smul,
        Linear.comp_smul, Category.comp_id, sub_self]) ≫
    (PreservesKernel.iso R (T - (δ * a) • 𝟙 F)).inv

/-- The kernel maps retain the prescribed restricted multiplier on the
actual inclusions. -/
theorem restrictionShiftedEigenMap_ι {Y : TopCat.{0}} (U : Opens Y)
    (F : Y.Sheaf (ModuleCat.{0} ℂ)) (T : F ⟶ F) (δ : ℂ)
    (f : (coefficientRestriction ℂ U).obj F ⟶ (coefficientRestriction ℂ U).obj F)
    (hf : f ≫ (coefficientRestriction ℂ U).map T =
      δ • ((coefficientRestriction ℂ U).map T ≫ f)) (a : ℂ) :
    restrictionShiftedEigenMap U F T δ f hf a ≫
        (coefficientRestriction ℂ U).map (eigenSheafι F T (δ * a)) =
      (coefficientRestriction ℂ U).map (eigenSheafι F T a) ≫ f := by
  simp only [restrictionShiftedEigenMap, eigenSheafι, Category.assoc,
    PreservesKernel.iso_inv_ι, kernel.lift_ι]

/-- A scalar-twisted generator square on an open restriction conjugates
all canonical character-subset projectors on that same restriction. -/
theorem restrictedProjector_twist {p : ℕ} [Fact p.Prime] {Y : TopCat.{0}}
    (U : Opens Y) (F : Y.Sheaf (ModuleCat.{0} ℂ)) (T : F ⟶ F)
    (hT : ∀ (y : Y) (v : (sheafStalk y).obj F),
      ∃ k : ℕ, (stalkEnd F T y ^ (p ^ k)) v = v)
    (δ : CommGroup.primaryComponent Circle p)
    (f : (coefficientRestriction ℂ U).obj F ⟶ (coefficientRestriction ℂ U).obj F)
    (hf : f ≫ (coefficientRestriction ℂ U).map T =
      ((δ : Circle) : ℂ) • ((coefficientRestriction ℂ U).map T ≫ f))
    (E : Set (CommGroup.primaryComponent Circle p)) :
    (coefficientRestriction ℂ U).map
        (sheafCharacterProjector F T p (Fact.out : p.Prime).pos hT
          (Submission.Lib.HS304CharacterGeometry.Chart.complexRoot '' E)) ≫ f =
      f ≫ (coefficientRestriction ℂ U).map
        (sheafCharacterProjector F T p (Fact.out : p.Prime).pos hT
          (Submission.Lib.HS304CharacterGeometry.Chart.complexRoot '' ((fun z => δ * z) '' E))) := by
  letI := restrictionPreservesColimits (K := ℂ) U
  have h := functorSheafProjector_reindex F T p (Fact.out : p.Prime).pos hT
    (coefficientRestriction ℂ U) (rootTranslation δ) f
    (fun a => restrictionShiftedEigenMap U F T ((δ : Circle) : ℂ) f hf a.1)
    (fun a => restrictionShiftedEigenMap_ι U F T ((δ : Circle) : ℂ) f hf a.1)
    (Submission.Lib.HS304CharacterGeometry.Chart.complexRoot '' E)
  rw [rootTranslation_image] at h
  exact h

end
end Submission.Obl.hs304_sheet_projector_conjugacy
