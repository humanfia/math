-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/ProperCharacterLocal.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o004/x0111, commit 23dc94aa2ee1,
-- Submission/Obl/hs304_local_exclusion/ProperCharacterLocal.lean.
import Submission.Obl.hs304_native_character_projectors_of_generator.ProperCharacterProjectors
import Submission.Lib.HS304CategoricalForms.FullSubcategoryCoproducts
import Submission.Lib.HS304CategoricalForms.CoproductOrthogonality

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! The actual proper character coproduct inside any full local category
stable under retracts. Only the transported object must belong initially. -/

namespace Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CategoricalForms
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] [CompactSpace X] [T2Space X]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ (TopCat.of X))]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ (orbitBase (p := p) (X := X)))]
  {Z Z' : TopCat.{0}} [T2Space Z]
  [HasDerivedCategory.{1} (CoeffSheaf ℝ Z)] [HasDerivedCategory.{1} (CoeffSheaf ℝ Z')]
  (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z)
  (P : ObjectProperty (DerivedSheaves (R := ℝ) Z')) [P.IsStableUnderRetracts]
  (hP : P (properOrbitObject t u))

/-- The actual object with its given local-category membership. -/
def properLocalObject : P.FullSubcategory := ⟨properOrbitObject t u, hP⟩

/-- Each character subsum belongs by its literal splitting. -/
def properLocalSubsum (S : Set (PowerRoot ℂ p)) : P.FullSubcategory :=
  ⟨properCharacterSubsum t u S, properCharacter_property t u P hP S⟩

/-- Individual character objects belong by their actual coordinate retractions. -/
def properLocalCharacter (a : PowerRoot ℂ p) : P.FullSubcategory :=
  ⟨(properCharacterFunctor t u).obj (eigenSheaf orbitCoefficientSheaf orbitGenerator a.1),
    properCharacterSummand_property t u P hP a⟩

/-- The actual coprojections, lifted by fullness. -/
def properLocalCofan (S : Set (PowerRoot ℂ p)) :
    Cofan (fun a : S => properLocalCharacter t u P hP a.1) :=
  FullSubcategoryCoproduct.lift P (fun a : S => properLocalCharacter t u P hP a.1)
    (properCharacterCofan t u S) (properCharacter_property t u P hP S)

/-- The specified infinite coproduct is a genuine coproduct in the local category. -/
def properLocalCofanIsColimit (S : Set (PowerRoot ℂ p)) :
    IsColimit (properLocalCofan t u P hP S) :=
  FullSubcategoryCoproduct.isColimit P (fun a : S => properLocalCharacter t u P hP a.1)
    (properCharacterCofan t u S) (properCharacter_property t u P hP S)
    (properCharacterCofanIsColimit t u S)

def properLocalInclusion (S : Set (PowerRoot ℂ p)) :
    properLocalSubsum t u P hP S ⟶ properLocalObject t u P hP :=
  ObjectProperty.homMk (properCharacterInclusion t u S)

def properLocalRetraction (S : Set (PowerRoot ℂ p)) :
    properLocalObject t u P hP ⟶ properLocalSubsum t u P hP S :=
  ObjectProperty.homMk (properCharacterRetraction t u S)

def properLocalProjector (S : Set (PowerRoot ℂ p)) :
    properLocalObject t u P hP ⟶ properLocalObject t u P hP :=
  ObjectProperty.homMk (properProjector t u S)

def properLocalGenerator : properLocalObject t u P hP ≅ properLocalObject t u P hP :=
  ObjectProperty.isoMk P (properGeneratorIso t u)

def properLocalScalar (a : PowerRoot ℂ p) :
    properLocalObject t u P hP ≅ properLocalObject t u P hP :=
  ObjectProperty.isoMk P (properScalarIso t u a)

def properLocalResolvent (S : Set (PowerRoot ℂ p)) (a : PowerRoot ℂ p) (ha : a ∉ S) :
    properLocalSubsum t u P hP S ≅ properLocalSubsum t u P hP S :=
  ObjectProperty.isoMk P (properResolventIso t u S a ha)

/-- Self-adjointness in the local category needs only the two geometric
isometry identities. All coproduct, membership and resolvent inputs are proved. -/
theorem properLocalProjector_selfAdjoint
    {D : Duality P.FullSubcategory} [D.functor.Additive]
    (A : D.Form) (e : A.obj ≅ properLocalObject t u P hP)
    (S : Set (PowerRoot ℂ p))
    (hgen : (e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom ≫
      A.pairing.hom ≫ D.map (e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom =
        A.pairing.hom)
    (hscalar : ∀ a : S, (e ≪≫ properLocalScalar t u P hP a.1 ≪≫ e.symm).hom ≫
      A.pairing.hom ≫ D.map (e ≪≫ properLocalScalar t u P hP a.1 ≪≫ e.symm).hom =
        A.pairing.hom) :
    A.SelfAdjoint (e.hom ≫ properLocalProjector t u P hP S ≫ e.inv) := by
  let c := properLocalCofan t u P hP S
  let i := properLocalInclusion t u P hP S ≫ e.inv
  let r := e.hom ≫ properLocalRetraction t u P hP S
  let j := properLocalInclusion t u P hP Sᶜ ≫ e.inv
  let s := e.hom ≫ properLocalRetraction t u P hP Sᶜ
  let T : A.Isometry A := ⟨e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm, hgen⟩
  let M (a : S) : A.Isometry A :=
    ⟨e ≪≫ properLocalScalar t u P hP a.1 ≪≫ e.symm, hscalar a⟩
  have ht (a : S) : a.1 ∉ Sᶜ := by simpa only [Set.mem_compl_iff, not_not] using a.2
  let R (a : S) := properLocalResolvent t u P hP Sᶜ a.1 (ht a)
  have hc : 𝟙 A.obj - r ≫ i = s ≫ j := by
    have h : 𝟙 (properLocalObject t u P hP) -
        properLocalRetraction t u P hP S ≫ properLocalInclusion t u P hP S =
      properLocalRetraction t u P hP Sᶜ ≫ properLocalInclusion t u P hP Sᶜ := by
      apply P.ι.map_injective
      exact properCharacter_complement t u S
    simpa only [r, i, s, j, Preadditive.comp_sub, Preadditive.sub_comp,
      Category.comp_id, Category.id_comp, Iso.hom_inv_id, Category.assoc] using
      congrArg (fun z => e.hom ≫ z ≫ e.inv) h
  have hi (a : S) : (c.inj a ≫ i) ≫ (T.iso.hom - (M a).iso.hom) = 0 := by
    have h : ((properLocalCofan t u P hP S).inj a ≫ properLocalInclusion t u P hP S) ≫
        ((properLocalGenerator t u P hP).hom - (properLocalScalar t u P hP a.1).hom) = 0 := by
      apply P.ι.map_injective
      exact properCharacter_annihilator t u S a
    simpa only [c, i, T, M, Iso.trans_hom, Iso.symm_hom, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.assoc, Iso.inv_hom_id_assoc, zero_comp] using
      congrArg (fun z => z ≫ e.inv) h
  have hj (a : S) : j ≫ (T.iso.inv - (M a).iso.inv) = (R a).hom ≫ j := by
    have h : properLocalInclusion t u P hP Sᶜ ≫
        ((properLocalGenerator t u P hP).inv - (properLocalScalar t u P hP a.1).inv) =
        (properLocalResolvent t u P hP Sᶜ a.1 (ht a)).hom ≫
          properLocalInclusion t u P hP Sᶜ := by
      apply P.ι.map_injective
      exact properCharacter_resolvent t u Sᶜ a.1 (ht a)
    simpa only [j, T, M, R, Iso.trans_inv, Iso.symm_inv, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun z => z ≫ e.inv) h
  have h := A.selfAdjoint_of_unitary_coproduct c (properLocalCofanIsColimit t u P hP S)
    i r j s hc T M hi R hj
  have hr : properLocalRetraction t u P hP S ≫ properLocalInclusion t u P hP S =
      properLocalProjector t u P hP S := by
    apply P.ι.map_injective
    exact properCharacterRetraction_inclusion t u S
  simpa only [r, i, Category.assoc, ← Category.assoc
    (properLocalRetraction t u P hP S), hr] using h

end
end Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
