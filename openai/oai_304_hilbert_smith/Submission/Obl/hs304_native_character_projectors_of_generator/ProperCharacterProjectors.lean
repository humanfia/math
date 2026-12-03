-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/ProperCharacterProjectors.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o004/x0111, commit 23dc94aa2ee1,
-- Submission/Obl/hs304_local_exclusion/ProperCharacterProjectors.lean.
import Submission.Obl.hs304_native_character_projectors_of_generator.ProperCharacterCoproducts
import Submission.Obl.hs304_native_character_projectors_of_generator.SheafCharacterResolvents
import Submission.Lib.HS304SheafCharacters.CoproductProjections

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Actual subset projectors, coprojections and split complements on the proper
transported character object. These are morphisms in the real derived category. -/

namespace Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open CategoryTheory CategoryTheory.Limits
open Submission.Obl.hs304_native_character_projectors_of_generator.Character Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.Character
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter Submission.Lib.HS304DerivedSheaves

noncomputable section

/-- Functorial transport of the normalized endomorphism comparison. -/
theorem map_transportEnd {C B E : Type*} [Category* C] [Category* B] [Category* E]
    [Preadditive C] [Preadditive B] [Preadditive E]
    (F : C ⥤ B) [F.Additive] (G : B ⥤ E) [G.Additive] {A : C} {Y : B}
    (e : Y ≅ F.obj A) (a : A ⟶ A) :
    G.map (transportEnd F e a) = transportEnd (F ⋙ G) (G.mapIso e) a := by
  simp [transportEnd]

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] [CompactSpace X] [T2Space X]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ (TopCat.of X))]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ (orbitBase (p := p) (X := X)))]
  {Z Z' : TopCat.{0}} [T2Space Z]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ Z)] [HasDerivedCategory.{1} (CoeffSheaf ℝ Z')]
  (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z)

/-- The original orbit-sheaf endomorphisms transported to the actual target object. -/
def properEndMap :
    (orbitCoefficientSheaf (p := p) (X := X) ⟶ orbitCoefficientSheaf) →+
      (properOrbitObject t u ⟶ properOrbitObject t u) :=
  transportEnd (properCharacterFunctor t u) (properCoefficientModelIso t u)

/-- The actual subset projector on the restricted proper derived image. -/
def properProjector (S : Set (PowerRoot ℂ p)) :
    properOrbitObject t u ⟶ properOrbitObject t u :=
  properEndMap t u (complexProjector S)

/-- This is literally the direct/inverse image of the original derived projector. -/
theorem properProjector_eq_image (S : Set (PowerRoot ℂ p)) :
    properProjector t u S = (derivedPullback (R := ℝ) u).map
      ((derivedPushforward (R := ℝ) t).map (projector S)) := by
  change transportEnd ((realDegreeZero ⋙ derivedPushforward (R := ℝ) t) ⋙
      derivedPullback (R := ℝ) u)
      ((derivedPullback (R := ℝ) u).mapIso
        ((derivedPushforward (R := ℝ) t).mapIso coefficientModelIso)) (complexProjector S) =
    (derivedPullback (R := ℝ) u).map ((derivedPushforward (R := ℝ) t).map
      (transportEnd realDegreeZero coefficientModelIso (complexProjector S)))
  rw [map_transportEnd realDegreeZero (derivedPushforward (R := ℝ) t),
    map_transportEnd (realDegreeZero ⋙ derivedPushforward (R := ℝ) t)
      (derivedPullback (R := ℝ) u)]

@[simp] theorem properProjector_empty : properProjector t u ∅ = 0 := by
  rw [properProjector_eq_image, projector_empty]
  simp

@[simp] theorem properProjector_univ : properProjector t u Set.univ = 𝟙 _ := by
  rw [properProjector_eq_image, projector_univ]
  simp [properOrbitObject]

theorem properProjector_union (S T : Set (PowerRoot ℂ p)) (h : Disjoint S T) :
    properProjector t u (S ∪ T) = properProjector t u S + properProjector t u T := by
  simp only [properProjector_eq_image, projector_union S T h, Functor.map_add]

theorem properProjector_comp (S T : Set (PowerRoot ℂ p)) :
    properProjector t u S ≫ properProjector t u T = properProjector t u (S ∩ T) := by
  simp only [properProjector_eq_image]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, projector_comp]

theorem properProjector_idempotent (S : Set (PowerRoot ℂ p)) :
    properProjector t u S ≫ properProjector t u S = properProjector t u S := by
  rw [properProjector_comp, Set.inter_self]

theorem properProjector_orthogonal (S T : Set (PowerRoot ℂ p)) (h : Disjoint S T) :
    properProjector t u S ≫ properProjector t u T = 0 := by
  rw [properProjector_comp, Set.disjoint_iff_inter_eq_empty.mp h, properProjector_empty]

/-- Finite character partitions give the actual identity endomorphism. -/
theorem sum_properProjector {ι : Type*} [Fintype ι] (S : ι → Set (PowerRoot ℂ p))
    (hS : ∀ a, ∃! i, a ∈ S i) : (∑ i, properProjector t u (S i)) = 𝟙 _ := by
  simp only [properProjector_eq_image]
  rw [← Functor.map_sum, ← Functor.map_sum, sum_projector S hS]
  simp [properOrbitObject]

/-- The actual image of an arbitrary algebraic character subsum. -/
abbrev properCharacterSubsum (S : Set (PowerRoot ℂ p)) : DerivedSheaves (R := ℝ) Z' :=
  (properCharacterFunctor t u).obj (characterSubsum orbitCoefficientSheaf orbitGenerator p S)

/-- Its concrete coprojections after derived transport. -/
def properCharacterCofan (S : Set (PowerRoot ℂ p)) :
    Cofan (fun a : S => (properCharacterFunctor t u).obj
      (eigenSheaf orbitCoefficientSheaf orbitGenerator a.1.1)) :=
  Cofan.mk (properCharacterSubsum t u S) (fun a =>
    (properCharacterFunctor t u).map
      (Sigma.ι (fun b : S => eigenSheaf orbitCoefficientSheaf orbitGenerator b.1.1) a))

/-- The previously proved preservation gives the actual universal coproduct property. -/
def properCharacterCofanIsColimit (S : Set (PowerRoot ℂ p)) :
    IsColimit (properCharacterCofan t u S) := by
  have := properCharacterFunctor_preservesCoproduct t u
    (fun a : S => eigenSheaf orbitCoefficientSheaf orbitGenerator a.1.1)
  exact isColimitCofanMkObjOfIsColimit (properCharacterFunctor t u)
    (fun a : S => eigenSheaf orbitCoefficientSheaf orbitGenerator a.1.1) _
    (coproductIsCoproduct _)

/-- The original subsum inclusion after the actual model comparison. -/
def properCharacterInclusion (S : Set (PowerRoot ℂ p)) :
    properCharacterSubsum t u S ⟶ properOrbitObject t u :=
  (properCharacterFunctor t u).map (characterSubsumι orbitCoefficientSheaf orbitGenerator p
    (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic S) ≫
    (properCoefficientModelIso t u).inv

/-- Its canonical retraction, transported through the same comparison. -/
def properCharacterRetraction (S : Set (PowerRoot ℂ p)) :
    properOrbitObject t u ⟶ properCharacterSubsum t u S :=
  (properCoefficientModelIso t u).hom ≫
    (properCharacterFunctor t u).map (characterSubsumRetraction orbitCoefficientSheaf orbitGenerator p
      (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic S)

@[simp] theorem properCharacterInclusion_retraction (S : Set (PowerRoot ℂ p)) :
    properCharacterInclusion t u S ≫ properCharacterRetraction t u S = 𝟙 _ := by
  simp only [properCharacterInclusion, properCharacterRetraction, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← CategoryTheory.Functor.map_comp, characterSubsumι_retraction]
  exact (properCharacterFunctor t u).map_id _

theorem properCharacterRetraction_inclusion (S : Set (PowerRoot ℂ p)) :
    properCharacterRetraction t u S ≫ properCharacterInclusion t u S = properProjector t u S := by
  change properCharacterRetraction t u S ≫ properCharacterInclusion t u S =
    (properCoefficientModelIso t u).hom ≫ (properCharacterFunctor t u).map (complexProjector S) ≫
      (properCoefficientModelIso t u).inv
  have h := congrArg (fun z => (properCoefficientModelIso t u).hom ≫
    (properCharacterFunctor t u).map z ≫ (properCoefficientModelIso t u).inv)
      (characterSubsumRetraction_ι orbitCoefficientSheaf orbitGenerator p
        (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic S)
  simpa only [properCharacterRetraction, properCharacterInclusion, complexProjector,
    CategoryTheory.Functor.map_comp, Category.assoc] using h

/-- The complementary subset gives the literal complementary split projector. -/
theorem properCharacter_complement (S : Set (PowerRoot ℂ p)) :
    𝟙 (properOrbitObject t u) - properCharacterRetraction t u S ≫ properCharacterInclusion t u S =
      properCharacterRetraction t u Sᶜ ≫ properCharacterInclusion t u Sᶜ := by
  have h := congrArg (fun z => (properCoefficientModelIso t u).hom ≫
    (properCharacterFunctor t u).map z ≫ (properCoefficientModelIso t u).inv)
      (characterSubsum_complement orbitCoefficientSheaf orbitGenerator p
        (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic S)
  simpa only [properCharacterRetraction, properCharacterInclusion, Functor.map_sub,
    CategoryTheory.Functor.map_id, Functor.map_comp, Preadditive.comp_sub, Preadditive.sub_comp,
    Category.id_comp, Iso.hom_inv_id, Category.assoc] using h

/-- The actual periodic generator after proper direct image and restriction. -/
def properGeneratorIso : properOrbitObject t u ≅ properOrbitObject t u :=
  properCoefficientModelIso t u ≪≫
    (properCharacterFunctor t u).mapIso (sheafGeneratorIso orbitCoefficientSheaf orbitGenerator p
      (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic) ≪≫
    (properCoefficientModelIso t u).symm

/-- Actual complex scalar multiplication, viewed on the real transported object. -/
def properScalarIso (a : PowerRoot ℂ p) : properOrbitObject t u ≅ properOrbitObject t u :=
  properCoefficientModelIso t u ≪≫
    (properCharacterFunctor t u).mapIso
      (sheafScalarIso orbitCoefficientSheaf p (Fact.out : p.Prime).pos a) ≪≫
    (properCoefficientModelIso t u).symm

/-- The transported inverse-generator resolvent is an actual isomorphism. -/
def properResolventIso (S : Set (PowerRoot ℂ p)) (a : PowerRoot ℂ p) (ha : a ∉ S) :
    properCharacterSubsum t u S ≅ properCharacterSubsum t u S :=
  (properCharacterFunctor t u).mapIso
    (characterSubsumResolventIso orbitCoefficientSheaf orbitGenerator p S a ha)

/-- The literal singleton annihilator on the actual transported coprojections. -/
theorem properCharacter_annihilator (S : Set (PowerRoot ℂ p)) (a : S) :
    ((properCharacterCofan t u S).inj a ≫ properCharacterInclusion t u S) ≫
      ((properGeneratorIso t u).hom - (properScalarIso t u a.1).hom) = 0 := by
  change ((properCharacterFunctor t u).map
    (Sigma.ι (fun b : S => eigenSheaf orbitCoefficientSheaf orbitGenerator b.1.1) a) ≫
    ((properCharacterFunctor t u).map
      (characterSubsumι orbitCoefficientSheaf orbitGenerator p
        (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic S) ≫
      (properCoefficientModelIso t u).inv)) ≫ _ = 0
  have h : eigenSheafι (orbitCoefficientSheaf (p := p) (X := X)) orbitGenerator a.1.1 ≫
      ((sheafGeneratorIso orbitCoefficientSheaf orbitGenerator p
        (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic).hom -
       (sheafScalarIso orbitCoefficientSheaf p (Fact.out : p.Prime).pos a.1).hom) = 0 := by
    simp [sheafScalarIso, Preadditive.comp_sub]
  have hi := congrArg (properCharacterFunctor t u).map
    (ι_characterSubsumι orbitCoefficientSheaf orbitGenerator p
      (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic S a)
  simp only [Functor.map_comp] at hi
  have hm := congrArg (fun z => (properCharacterFunctor t u).map z ≫
    (properCoefficientModelIso t u).inv) h
  simpa only [properCharacterCofan, properCharacterInclusion,
    properGeneratorIso, properScalarIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_sub, Functor.map_comp, Functor.map_zero,
    zero_comp, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
    Iso.inv_hom_id_assoc,
    ← Category.assoc ((properCharacterFunctor t u).map
      (Sigma.ι (fun b : S => eigenSheaf orbitCoefficientSheaf orbitGenerator b.1.1) a)),
    hi] using hm

/-- The literal inverse resolvent equality after proper derived transport. -/
theorem properCharacter_resolvent (S : Set (PowerRoot ℂ p))
    (a : PowerRoot ℂ p) (ha : a ∉ S) :
    properCharacterInclusion t u S ≫
      ((properGeneratorIso t u).inv - (properScalarIso t u a).inv) =
      (properResolventIso t u S a ha).hom ≫ properCharacterInclusion t u S := by
  have h := congrArg (fun z => (properCharacterFunctor t u).map z ≫
    (properCoefficientModelIso t u).inv)
    (characterSubsum_resolvent orbitCoefficientSheaf orbitGenerator p
      (Fact.out : p.Prime).pos orbitCoefficientStalk_locally_periodic S a ha)
  simpa only [properCharacterInclusion, properGeneratorIso, properScalarIso,
    properResolventIso, sheafScalarIso, Iso.trans_inv, Iso.symm_inv,
    Functor.mapIso_inv, Functor.mapIso_hom, Functor.map_sub, Functor.map_comp,
    Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
    Iso.inv_hom_id_assoc] using h

/-- Every character subsum is an actual retract before any pairing is chosen. -/
def properCharacterRetract (S : Set (PowerRoot ℂ p)) :
    Retract (properCharacterSubsum t u S) (properOrbitObject t u) where
  i := properCharacterInclusion t u S
  r := properCharacterRetraction t u S
  retract := properCharacterInclusion_retraction t u S

/-- Every property stable under retracts passes to all actual character subsums. -/
theorem properCharacter_property (P : ObjectProperty (DerivedSheaves (R := ℝ) Z'))
    [P.IsStableUnderRetracts] (hP : P (properOrbitObject t u))
    (S : Set (PowerRoot ℂ p)) : P (properCharacterSubsum t u S) :=
  ObjectProperty.prop_of_retract P (properCharacterRetract t u S) hP

/-- Each individual character object is an actual retract of the proper image. -/
def properCharacterSummandRetract (a : PowerRoot ℂ p) :
    Retract ((properCharacterFunctor t u).obj
      (eigenSheaf orbitCoefficientSheaf orbitGenerator a.1)) (properOrbitObject t u) where
  i := (properCharacterFunctor t u).map
    (eigenSheafι orbitCoefficientSheaf orbitGenerator a.1) ≫ (properCoefficientModelIso t u).inv
  r := (properCoefficientModelIso t u).hom ≫
    (properCharacterFunctor t u).map (orbitCharacterCoproductIso.inv ≫
      coproductProjection (fun b : PowerRoot ℂ p =>
        eigenSheaf orbitCoefficientSheaf orbitGenerator b.1) a)
  retract := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← CategoryTheory.Functor.map_comp]
    have h : eigenSheafι (orbitCoefficientSheaf (p := p) (X := X)) orbitGenerator a.1 ≫
        (orbitCharacterCoproductIso.inv ≫ coproductProjection
          (fun b : PowerRoot ℂ p => eigenSheaf orbitCoefficientSheaf orbitGenerator b.1) a) = 𝟙 _ := by
      change eigenSheafι _ _ _ ≫ ((characterCoproductIso _ _ _ _ _).inv ≫ _) = _
      rw [← Category.assoc, eigenSheafι_characterCoproductIso_inv,
        ι_coproductProjection_self]
    rw [h, CategoryTheory.Functor.map_id]

/-- Retract-stable properties also hold on the individual coproduct summands. -/
theorem properCharacterSummand_property
    (P : ObjectProperty (DerivedSheaves (R := ℝ) Z')) [P.IsStableUnderRetracts]
    (hP : P (properOrbitObject t u)) (a : PowerRoot ℂ p) :
    P ((properCharacterFunctor t u).obj (eigenSheaf orbitCoefficientSheaf orbitGenerator a.1)) :=
  ObjectProperty.prop_of_retract P (properCharacterSummandRetract t u a) hP

end
end Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
