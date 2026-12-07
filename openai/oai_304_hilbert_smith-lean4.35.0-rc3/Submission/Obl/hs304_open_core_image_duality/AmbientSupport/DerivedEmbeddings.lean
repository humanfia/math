-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/DerivedEmbeddings.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0605, commit 3a2c572faf9891ff4215f301304d2208190d9389;
-- Submission/Lib/HS304DerivedEmbeddings.lean. The unadmitted DerivedEmbeddings candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Lib.HS304DerivedSheaves.DerivedSheaves
import Submission.Lib.HS304DerivedSheaves.DerivedPullback
import Mathlib.CategoryTheory.Localization.Adjunction


set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! A fully faithful functor preserving injectives has fully faithful derived direct image. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedFaithful

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [F.PreservesInjectiveObjects]

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] in
/-- Bounded-below injective resolutions remain K-injective after the functor. -/
theorem mappedInjectives_isKInjective (K : HomotopyCategory.Plus (InjectiveObject C)) :
    CochainComplex.IsKInjective
      ((F.mapHomotopyCategoryPlus.obj
        ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)).obj.as) := by
  rcases K with ⟨K, hK⟩
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  obtain ⟨n, hn⟩ := (HomotopyCategory.plus_quotient_obj_iff L).mp hK
  change CochainComplex.IsKInjective
    ((F.mapHomologicalComplex (.up ℤ)).obj
      (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L))
  have (i : ℤ) : Injective
      (((F.mapHomologicalComplex (.up ℤ)).obj
        (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj L)).X i) := by
    dsimp
    infer_instance
  exact CochainComplex.isKInjective_of_injective _ n

variable [F.Full] [F.Faithful]

/-- On injective representatives the derived map is the homotopy map conjugated
by the actual canonical derived units. -/
theorem derived_map_bijective_on_injectives
    (X Y : HomotopyCategory.Plus (InjectiveObject C)) :
    Function.Bijective (F.rightDerivedFunctorPlus.map :
      (DerivedCategory.Plus.Qh.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X) ⟶
        DerivedCategory.Plus.Qh.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj Y)) → _) := by
  let I := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  let FX := asIso (F.rightDerivedFunctorPlusUnith.app (I.obj X))
  let FY := asIso (F.rightDerivedFunctorPlusUnith.app (I.obj Y))
  have hsrc : CochainComplex.IsKInjective (I.obj Y).obj.as :=
    mappedInjectives_isKInjective (𝟭 C) Y
  have hQ := DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
    (F.mapHomotopyCategoryPlus.obj (I.obj X))
    (F.mapHomotopyCategoryPlus.obj (I.obj Y)) (mappedInjectives_isKInjective F Y)
  have hF := (Functor.FullyFaithful.ofFullyFaithful F.mapHomotopyCategoryPlus).map_bijective
    (I.obj X) (I.obj Y)
  have hb : Function.Bijective (fun f : I.obj X ⟶ I.obj Y =>
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map f)) := by
    have hc := (Iso.homCongr FX FY).bijective.comp (hQ.comp hF)
    change Function.Bijective (fun f : I.obj X ⟶ I.obj Y =>
      FX.inv ≫ DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map f) ≫ FY.hom) at hc
    have heq : (fun f : I.obj X ⟶ I.obj Y =>
        F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map f)) =
        (fun f : I.obj X ⟶ I.obj Y =>
          FX.inv ≫ DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map f) ≫ FY.hom) := by
      funext f
      have h := F.rightDerivedFunctorPlusUnith.naturality f
      exact (Iso.inv_hom_id_assoc FX _).symm.trans
        (congrArg (fun z => FX.inv ≫ z) h.symm)
    rw [heq]
    exact hc

  have hsource := DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
    (I.obj X) (I.obj Y) hsrc
  constructor
  · intro f g hfg
    obtain ⟨f, rfl⟩ := hsource.surjective f
    obtain ⟨g, rfl⟩ := hsource.surjective g
    exact congrArg DerivedCategory.Plus.Qh.map (hb.injective hfg)
  · intro f
    obtain ⟨g, hg⟩ := hb.surjective f
    exact ⟨DerivedCategory.Plus.Qh.map g, hg⟩

/-- Full faithfulness on the chosen derived categories, with no exactness assumption on F. -/
def rightDerivedFullyFaithful : F.rightDerivedFunctorPlus.FullyFaithful := by
  let L := (InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  letI : F.rightDerivedFunctorPlus.Full :=
    F.rightDerivedFunctorPlus.full_of_comp_essSurj L (fun {X Y} f =>
      (derived_map_bijective_on_injectives F X Y).surjective f)
  letI : F.rightDerivedFunctorPlus.Faithful :=
    F.rightDerivedFunctorPlus.faithful_of_comp_essSurj L (fun {X Y} f g h =>
      (derived_map_bijective_on_injectives F X Y).injective h)
  exact Functor.FullyFaithful.ofFullyFaithful _

end
end Submission.Obl.hs304_open_core_image_duality.AmbientSupport.DerivedFaithful


set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Full faithfulness of actual open-embedding direct images. -/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport.Embeddings

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- For an inducing map, inverse image on opens is a localization.
After taking opposites, this makes presheaf direct image fully faithful. -/
def inducingPresheafFullyFaithful (A : Type*) [Category* A] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsInducing i) :
    (TopCat.Presheaf.pushforward A i).FullyFaithful := by
  letI : hi.functor.Full := by
    constructor
    intro U V a
    refine ⟨homOfLE ?_, Subsingleton.elim _ _⟩
    have h := ((Opens.map i).map a).le
    change (Opens.map i).obj (hi.functorObj U) ≤ (Opens.map i).obj (hi.functorObj V) at h
    simpa only [hi.map_functorObj] using h
  letI : hi.functor.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  let W := (MorphismProperty.isomorphisms (Opens X)).inverseImage (Opens.map i)
  letI : (Opens.map i).IsLocalization W := hi.adjunction.isLocalization
  exact Localization.fullyFaithfulWhiskeringLeft (Opens.map i).op W.op A

/-- Open embeddings are inducing maps. -/
def openPresheafFullyFaithful (A : Type*) [Category* A] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    (TopCat.Presheaf.pushforward A i).FullyFaithful :=
  inducingPresheafFullyFaithful A i hi.isEmbedding.isInducing

/-- The fully faithful presheaf image restricts to the actual full sheaf categories. -/
def inducingSheafFullyFaithful (A : Type*) [Category* A] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsInducing i) :
    (TopCat.Sheaf.pushforward A i).FullyFaithful := by
  have h := (Functor.FullyFaithful.ofFullyFaithful (TopCat.Sheaf.forget A X)).comp
    (inducingPresheafFullyFaithful A i hi)
  change (TopCat.Sheaf.pushforward A i ⋙ TopCat.Sheaf.forget A Y).FullyFaithful at h
  exact h.ofCompFaithful

def openSheafFullyFaithful (A : Type*) [Category* A] {X Y : TopCat.{0}}
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    (TopCat.Sheaf.pushforward A i).FullyFaithful :=
  inducingSheafFullyFaithful A i hi.isEmbedding.isInducing

/-- Every inducing map has fully faithful actual bounded-below derived direct image. -/
def derivedInducingFullyFaithful (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} R) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} R) Y)]
    (i : X ⟶ Y) (hi : Topology.IsInducing i) :
    (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := R) i).FullyFaithful := by
  let h := inducingSheafFullyFaithful (ModuleCat R) i hi
  letI := h.full
  letI := h.faithful
  exact DerivedFaithful.rightDerivedFullyFaithful (TopCat.Sheaf.pushforward (ModuleCat R) i)

def derivedOpenFullyFaithful (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} R) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} R) Y)]
    (i : X ⟶ Y) (hi : Topology.IsOpenEmbedding i) :
    (Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := R) i).FullyFaithful :=
  derivedInducingFullyFaithful R i hi.isEmbedding.isInducing

/-- The counit of the actual derived inverse-image/direct-image adjunction
is invertible for inducing maps, including open and closed embeddings. -/
theorem derivedInducingCounit_isIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} R) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} R) Y)]
    (i : X ⟶ Y) (hi : Topology.IsInducing i) :
    IsIso (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
      (R := R) i).counit := by
  let h := derivedInducingFullyFaithful R i hi
  let := h.full
  let := h.faithful
  infer_instance

/-- The identification uses the actual adjunction counit. -/
def derivedInducingImageIso (R : Type) [Ring R] {X Y : TopCat.{0}}
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} R) X)]
    [HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} R) Y)]
    (i : X ⟶ Y) (hi : Topology.IsInducing i) :
    Submission.Lib.HS304DerivedSheaves.derivedPushforward (R := R) i ⋙
      Submission.Lib.HS304DerivedSheaves.derivedPullback (R := R) i ≅
        𝟭 (DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{0} R) X)) := by
  letI := derivedInducingCounit_isIso R i hi
  exact asIso (Submission.Lib.HS304DerivedSheaves.derivedPullbackPushforwardAdjunction
    (R := R) i).counit


end
end Submission.Obl.hs304_open_core_image_duality.AmbientSupport.Embeddings
