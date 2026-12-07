import Submission.Obl.hs304_concrete_character_measures.EvaluatedSimilitudes
import Submission.Obl.hs304_concrete_character_measures.ProperScaledResolvents
import Submission.Obl.hs304_concrete_character_measures.CharacterHomologyCoproducts
import Submission.Lib.HS304PointWitt.PointCoefficients

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CategoricalForms
open Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
open scoped Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open scoped Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter

noncomputable section

local instance charSimDerived (Z : TopCat.{0}) : HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance charSimSheafLinear (Z : TopCat.{0}) : Linear ℝ (RealSheaf Z) := realSheafLinear Z
local instance charSimAmbientLinear (Z : TopCat.{0}) : Linear ℝ (Ambient Z) := ambientLinear Z
local instance charSimHomologyLinear (Z : TopCat.{0}) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RealSheaf Z) q).Linear ℝ := by
  letI := Submission.Lib.HS304PointWitt.derived_homology_linear (C := RealSheaf Z) q
  change (DerivedCategory.Plus.ι (C := RealSheaf Z) ⋙ DerivedCategory.homologyFunctor (RealSheaf Z) q).Linear ℝ
  infer_instance

variable {p : ℕ} [Fact p.Prime] {X : Type} [TopologicalSpace X]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] [CompactSpace X] [T2Space X]
    {Z Z' : TopCat.{0}} [T2Space Z]
    (t : orbitBase (p := p) (X := X) ⟶ Z) (u : Z' ⟶ Z)
    (P : ObjectProperty (Ambient Z')) [P.IsStableUnderRetracts]
    (hP : P (properOrbitObject t u))

/-- The full character subsum is literally the entire proper local
object, using its two actual retraction identities. -/
def properLocalUnivIso : properLocalSubsum t u P hP Set.univ ≅ properLocalObject t u P hP where
  hom := properLocalInclusion t u P hP Set.univ
  inv := properLocalRetraction t u P hP Set.univ
  hom_inv_id := by
    apply P.ι.map_injective
    exact properCharacterInclusion_retraction t u Set.univ
  inv_hom_id := by
    apply P.ι.map_injective
    exact (properCharacterRetraction_inclusion t u Set.univ).trans (properProjector_univ t u)

/-- The actual primary-character generator cannot be a nonzero real
similitude off the two unit signs on any cohomology degree. This evaluates
the full metric composite, including its actual dual. -/
theorem properLocalGenerator_similitude_pairing_zero_of_separated
    {D : Submission.Lib.HS304CategoricalForms.Duality P.FullSubcategory} [D.functor.Additive]
    (A : D.Form) (e : A.obj ≅ properLocalObject t u P hP) (q : ℤ) (c : ℝ)
    (hgen : (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map
      ((e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom ≫ A.pairing.hom ≫
        D.map (e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom) =
      c • (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom)
    (hscalar : ∀ a : PowerRoot ℂ p,
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map
        ((e ≪≫ properLocalScalar t u P hP a ≪≫ e.symm).hom ≫ A.pairing.hom ≫
          D.map (e ≪≫ properLocalScalar t u P hP a ≪≫ e.symm).hom) =
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom)
    (hD : ∀ (r : ℝ) (m : End A.obj), D.map (r • m) = r • D.map m)
    (hsep : ∀ a b : PowerRoot ℂ p, (c : ℂ) * b.val⁻¹ - a.val⁻¹ ≠ 0) :
    (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom = 0 := by
  let F := P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q
  let s := properLocalCofan t u P hP Set.univ
  let i := (properLocalUnivIso t u P hP).hom ≫ e.inv
  let T := e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm
  let M (a : (Set.univ : Set (PowerRoot ℂ p))) :=
    e ≪≫ properLocalScalar t u P hP a.val ≪≫ e.symm
  have hi (a : (Set.univ : Set (PowerRoot ℂ p))) :
      (s.inj a ≫ i) ≫ (T.hom - (M a).hom) = 0 := by
    have h : ((properLocalCofan t u P hP Set.univ).inj a ≫
        properLocalInclusion t u P hP Set.univ) ≫
        ((properLocalGenerator t u P hP).hom - (properLocalScalar t u P hP a.val).hom) = 0 := by
      apply P.ι.map_injective
      exact properCharacter_annihilator t u Set.univ a
    simpa only [s, i, properLocalUnivIso, T, M, Iso.trans_hom, Iso.symm_hom,
      Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc,
      Iso.inv_hom_id_assoc, zero_comp] using congrArg (fun z => z ≫ e.inv) h
  have hR (a : (Set.univ : Set (PowerRoot ℂ p))) :
      IsIso (c • T.inv - (M a).inv) := by
    haveI := proper_local_scaled_inverse_resolvent_isIso_of_separated t u P hP c a.val (hsep a.val)
    have he : c • T.inv - (M a).inv =
        e.hom ≫ (c • (properLocalGenerator t u P hP).inv -
          (properLocalScalar t u P hP a.val).inv) ≫ e.inv := by
      simp only [T, M, Iso.trans_inv, Iso.symm_inv, Linear.comp_smul,
        Linear.smul_comp, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
    rw [he]
    infer_instance
  exact map_pairing_zero_of_similitude_coproduct D A F hD s
    (properLocalCharacter_homologyCofanIsColimit t u P hP Set.univ q)
    i T M c hgen (fun a => hscalar a.val) hi hR


/-- The actual cohomological pairing retains at most a unit sign. -/
theorem properLocalGenerator_similitude_sq_eq_one_or_pairing_zero
    {D : Submission.Lib.HS304CategoricalForms.Duality P.FullSubcategory} [D.functor.Additive]
    (A : D.Form) (e : A.obj ≅ properLocalObject t u P hP) (q : ℤ) (c : ℝ)
    (hgen : (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map
      ((e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom ≫ A.pairing.hom ≫
        D.map (e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom) =
      c • (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom)
    (hscalar : ∀ a : PowerRoot ℂ p,
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map
        ((e ≪≫ properLocalScalar t u P hP a ≪≫ e.symm).hom ≫ A.pairing.hom ≫
          D.map (e ≪≫ properLocalScalar t u P hP a ≪≫ e.symm).hom) =
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom)
    (hD : ∀ (r : ℝ) (m : End A.obj), D.map (r • m) = r • D.map m) :
    c * c = 1 ∨
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom = 0 := by
  by_cases hc : c * c = 1
  · exact Or.inl hc
  · exact Or.inr (properLocalGenerator_similitude_pairing_zero_of_separated
      t u P hP A e q c hgen hscalar hD
      (scaled_inverse_character_ne_zero p (Fact.out : p.Prime).pos c hc))

/-- Every real similitude of the odd-primary generator preserves the full evaluated metric. -/
theorem properLocalGenerator_preserves_of_odd_similitude
    {D : Submission.Lib.HS304CategoricalForms.Duality P.FullSubcategory} [D.functor.Additive]
    (hodd : Odd p) (A : D.Form) (e : A.obj ≅ properLocalObject t u P hP) (q : ℤ) (c : ℝ)
    (hgen : (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map
      ((e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom ≫ A.pairing.hom ≫
        D.map (e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom) =
      c • (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom)
    (hscalar : ∀ a : PowerRoot ℂ p,
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map
        ((e ≪≫ properLocalScalar t u P hP a ≪≫ e.symm).hom ≫ A.pairing.hom ≫
          D.map (e ≪≫ properLocalScalar t u P hP a ≪≫ e.symm).hom) =
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom)
    (hD : ∀ (r : ℝ) (m : End A.obj), D.map (r • m) = r • D.map m) :
    (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map
      ((e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom ≫ A.pairing.hom ≫
        D.map (e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom) =
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (RealSheaf Z') q).map A.pairing.hom := by
  by_cases hc : c = 1
  · simpa only [hc, one_smul] using hgen
  · have hz := properLocalGenerator_similitude_pairing_zero_of_separated
      t u P hP A e q c hgen hscalar hD
      (scaled_inverse_character_ne_zero_of_odd p (Fact.out : p.Prime).pos hodd c hc)
    simpa only [hz, smul_zero] using hgen

end
end Submission.Obl.hs304_concrete_character_measures
