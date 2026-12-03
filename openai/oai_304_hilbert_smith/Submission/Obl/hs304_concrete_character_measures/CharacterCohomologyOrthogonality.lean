-- Continued from this LOT tree, o166/x1296, revision f22088e6f6e90a4b1c6e85c8d00b480922632269
-- Source: Submission/Obl/hs304_concrete_character_measures/CharacterCohomologyOrthogonality.lean; earlier source credits retained.
import Submission.Obl.hs304_concrete_character_measures.CharacterHomologyCoproducts
import Submission.Obl.hs304_concrete_character_measures.EvaluatedResolvents

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafCharacters Submission.Lib.HS304DerivedSheaves
open Submission.Lib.HS304CategoricalForms
open Submission.Obl.hs304_native_character_projectors_of_generator.DerivedCharacter
open scoped Submission.Lib.HS304SheafCharacters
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

/-- The literal local character projector has zero off-diagonal pairing
on actual cohomology as soon as the generator and circle scalars preserve
the pairing on that cohomology. The actual cofan premise is proved here. -/
theorem properLocalProjector_cohomology_cross
    {D : Duality P.FullSubcategory} [D.functor.Additive]
    (A : D.Form) (e : A.obj ≅ properLocalObject t u P hP)
    (S : Set (PowerRoot ℂ p)) (q : ℤ)
    (hgen : (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q).map
      ((e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom ≫
        A.pairing.hom ≫ D.map (e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm).hom) =
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q).map A.pairing.hom)
    (hscalar : ∀ a : S,
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q).map
        ((e ≪≫ properLocalScalar t u P hP a.1 ≪≫ e.symm).hom ≫
          A.pairing.hom ≫ D.map (e ≪≫ properLocalScalar t u P hP a.1 ≪≫ e.symm).hom) =
      (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q).map A.pairing.hom) :
    (P.ι ⋙ DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q).map
      ((e.hom ≫ properLocalProjector t u P hP S ≫ e.inv) ≫ A.pairing.hom ≫
        D.map (𝟙 _ - (e.hom ≫ properLocalProjector t u P hP S ≫ e.inv))) = 0 := by
  -- The annihilator, complement and resolvent transport calculations adapt
  -- the accepted o240 ProperCharacterLocal.properLocalProjector_selfAdjoint.
  -- The new argument evaluates full pairing composites and uses the actual
  -- cohomological cofan, without exact generator self-adjointness.
  let F := P.ι ⋙ DerivedCategory.Plus.homologyFunctor (CoeffSheaf ℝ Z') q
  let c := properLocalCofan t u P hP S
  let i := properLocalInclusion t u P hP S ≫ e.inv
  let r := e.hom ≫ properLocalRetraction t u P hP S
  let j := properLocalInclusion t u P hP Sᶜ ≫ e.inv
  let s := e.hom ≫ properLocalRetraction t u P hP Sᶜ
  let T := e ≪≫ properLocalGenerator t u P hP ≪≫ e.symm
  let M (a : S) := e ≪≫ properLocalScalar t u P hP a.1 ≪≫ e.symm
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
  have hi (a : S) : (c.inj a ≫ i) ≫ (T.hom - (M a).hom) = 0 := by
    have h : ((properLocalCofan t u P hP S).inj a ≫ properLocalInclusion t u P hP S) ≫
        ((properLocalGenerator t u P hP).hom - (properLocalScalar t u P hP a.1).hom) = 0 := by
      apply P.ι.map_injective
      exact properCharacter_annihilator t u S a
    simpa only [c, i, T, M, Iso.trans_hom, Iso.symm_hom, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.assoc, Iso.inv_hom_id_assoc, zero_comp] using
      congrArg (fun z => z ≫ e.inv) h
  have hj (a : S) : j ≫ (T.inv - (M a).inv) = (R a).hom ≫ j := by
    have h : properLocalInclusion t u P hP Sᶜ ≫
        ((properLocalGenerator t u P hP).inv - (properLocalScalar t u P hP a.1).inv) =
        (properLocalResolvent t u P hP Sᶜ a.1 (ht a)).hom ≫
          properLocalInclusion t u P hP Sᶜ := by
      apply P.ι.map_injective
      exact properCharacter_resolvent t u Sᶜ a.1 (ht a)
    simpa only [j, T, M, R, Iso.trans_inv, Iso.symm_inv, Preadditive.comp_sub,
      Preadditive.sub_comp, Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun z => z ≫ e.inv) h
  have hcross := map_cross_zero_of_unitary_coproduct D A F c
    (properLocalCharacter_homologyCofanIsColimit t u P hP S q) i j T M hgen hscalar hi R hj
  have hri : r ≫ i = e.hom ≫ properLocalProjector t u P hP S ≫ e.inv := by
    have hr : properLocalRetraction t u P hP S ≫ properLocalInclusion t u P hP S =
        properLocalProjector t u P hP S := by
      apply P.ι.map_injective
      exact properCharacterRetraction_inclusion t u S
    dsimp only [r, i]
    simp only [Category.assoc]
    rw [← Category.assoc (properLocalRetraction t u P hP S), hr]
  change F.map ((e.hom ≫ properLocalProjector t u P hP S ≫ e.inv) ≫ A.pairing.hom ≫
    D.map (𝟙 _ - (e.hom ≫ properLocalProjector t u P hP S ≫ e.inv))) = 0
  rw [← hri, hc]
  have he : (r ≫ i) ≫ A.pairing.hom ≫ D.map (s ≫ j) =
      r ≫ (i ≫ A.pairing.hom ≫ D.map j) ≫ D.map s := by
    rw [D.map_comp]
    simp only [Category.assoc]
  rw [he]
  calc
    _ = F.map r ≫ F.map (i ≫ A.pairing.hom ≫ D.map j) ≫ F.map (D.map s) := by
      simp only [F.map_comp, Category.assoc]
    _ = 0 := by
      rw [hcross]
      simp only [zero_comp, comp_zero]

end
end Submission.Obl.hs304_concrete_character_measures
