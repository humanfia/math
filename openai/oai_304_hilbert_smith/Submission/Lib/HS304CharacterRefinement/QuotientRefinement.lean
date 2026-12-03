-- Adapted from: here:o166
-- Source: o166/x0899, commit 2ed30d7, QuotientRefinement.lean.
import Submission.Lib.HS304CharacterRefinement.DualityLift
import Submission.Lib.HS304CharacterRefinement.ProjectorTransport

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Submission.Lib.HS304CharacterRefinement

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

section Roof

variable {C B B' : Type*} [Category* C] [Category* B] [Category* B']

/-- A natural comparison carries a localization roof to the same roof. -/
theorem transportLocalizationRoof (Q : C ⥤ B) (Q' : C ⥤ B') (F : B ⥤ B')
    (e : Q ⋙ F ≅ Q') {A A' M : C} (s : M ⟶ A) (t : M ⟶ A')
    [IsIso (Q.map s)] [IsIso (Q'.map s)] :
    e.inv.app A ≫ F.map (inv (Q.map s) ≫ Q.map t) ≫ e.hom.app A' =
      inv (Q'.map s) ≫ Q'.map t := by
  apply (cancel_epi (Q'.map s)).mp
  simp only [Functor.map_comp, Functor.map_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc (Q'.map s), e.inv.naturality s]
  simp only [Functor.comp_map, Category.assoc, IsIso.hom_inv_id_assoc]
  exact NatIso.naturality_1 e t

end Roof

local instance refinementDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance refinementTests (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance refinementLocal {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

variable {j : ℕ} (T : Geometry j) (X : TestSpace) (U V : Opens X.top)
  (hUV : U ≤ V)

include hUV in
theorem supportIn_mono : supportIn T X U ≤ supportIn T X V := by
  rintro A ⟨K, hK, hKU, hA⟩
  exact ⟨K, hK, hKU.trans hUV, hA⟩

variable (LU : LocalizedTheory T X U) (LV : LocalizedTheory T X V)
  [hsU : (supportIn T X U).IsTriangulated] [hsV : (supportIn T X V).IsTriangulated]

local instance refinementProjectionU :
    LU.projection.functor.IsLocalization (supportIn T X U).trW := by
  rw [LU.projection_eq]
  infer_instance
local instance refinementProjectionV :
    LV.projection.functor.IsLocalization (supportIn T X V).trW := by
  rw [LV.projection_eq]
  infer_instance

include hUV in
theorem refinement_inverts : (supportIn T X U).trW.IsInvertedBy LV.projection.functor :=
  fun _ _ s hs => Localization.inverts LV.projection.functor (supportIn T X V).trW s
    (ObjectProperty.trW_monotone (supportIn_mono T X U V hUV) s hs)

/-- Enlarge the removed open set by the universal property of the quotient. -/
def quotientRefinement : ExactDualityFunctor LU.duality LV.duality :=
  liftExactDualityFunctor LU.projection LV.projection (supportIn T X U).trW
    (refinement_inverts T X U V hUV LV)

def quotientRefinementComparison : DualityFunctor.CompositionComparison
    LU.projection.toDualityFunctor (quotientRefinement T X U V hUV LU LV).toDualityFunctor
    LV.projection.toDualityFunctor :=
  liftCompositionComparison LU.projection.toDualityFunctor LV.projection.toDualityFunctor
    (supportIn T X U).trW (refinement_inverts T X U V hUV LV)

def refinementWittMap : WittGroup LU.duality →+ WittGroup LV.duality :=
  mapSharedWittGroup LU.exact LV.exact (quotientRefinement T X U V hUV LU LV)

theorem refinementWittMap_square :
    (refinementWittMap T X U V hUV LU LV).comp LU.wittMap = LV.wittMap := by
  have hU := mapSharedWittGroup_unique (T.exact X) LU.exact LU.projection
    LU.wittMap LU.wittMap_class
  have hV := mapSharedWittGroup_unique (T.exact X) LV.exact LV.projection
    LV.wittMap LV.wittMap_class
  rw [hU, hV]
  exact (mapSharedWittGroup_composition (T.exact X) LU.exact LV.exact
    LU.projection (quotientRefinement T X U V hUV LU LV) LV.projection
      (quotientRefinementComparison T X U V hUV LU LV)).symm

theorem refinementWittMap_inverse (z : WittGroup LU.duality) :
    LV.equivalence.symm (refinementWittMap T X U V hUV LU LV z) = LU.equivalence.symm z := by
  apply LV.equivalence.injective
  rw [LV.equivalence.apply_symm_apply]
  have h := DFunLike.congr_fun (refinementWittMap_square T X U V hUV LU LV)
    (LU.equivalence.symm z)
  change refinementWittMap T X U V hUV LU LV
      (LU.equivalence (LU.equivalence.symm z)) =
    LV.equivalence (LU.equivalence.symm z) at h
  rw [LU.equivalence.apply_symm_apply] at h
  exact h

/-- Refining the quotient preserves the very same punctured germ, with its
actual roof. This uses the inclusion of closed complements. -/
theorem refinement_hasGerm (b : X.top) {A B : TestCategory X.top}
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B)
    (q : LU.projection.functor.obj A ⟶ LU.projection.functor.obj B)
    (hq : LU.HasGerm b f q) :
    let F := quotientRefinement T X U V hUV LU LV
    let e := (quotientRefinementComparison T X U V hUV LU LV).iso
    LV.HasGerm b f (e.inv.app A ≫ F.functor.map q ≫ e.hom.app B) := by
  obtain ⟨M, s, t, hs, hi, hq, N, l, hl, hcov, he⟩ := hq
  letI := hi
  have hs' := ObjectProperty.trW_monotone (supportIn_mono T X U V hUV) s hs
  haveI := Localization.inverts LV.projection.functor (supportIn T X V).trW s hs'
  refine ⟨M, s, t, hs', inferInstance, ?_, N, l, hl, ?_, he⟩
  · rw [hq]
    exact transportLocalizationRoof LU.projection.functor LV.projection.functor
      (quotientRefinement T X U V hUV LU LV).functor
      (quotientRefinementComparison T X U V hUV LU LV).iso s t
  · exact (Set.compl_subset_compl.mpr hUV).trans hcov

/-- The defining comparison intertwines the unique additive germ lifts. -/
theorem refinement_germ_hom (GU : LU.Germs) (GV : LV.Germs)
    (b : X.top) (hb : b ∈ U) (A B : TestCategory X.top)
    (f : (coreRestriction T X b).obj A ⟶ (coreRestriction T X b).obj B) :
    let F := quotientRefinement T X U V hUV LU LV
    let e := (quotientRefinementComparison T X U V hUV LU LV).iso
    e.inv.app A ≫ F.functor.map (GU.hom b hb A B f) ≫ e.hom.app B =
      GV.hom b (hUV hb) A B f := by
  apply GV.unique b (hUV hb) A B f
  exact refinement_hasGerm T X U V hUV LU LV b f _ (GU.represents b hb A B f)

/-- The defining coherent comparison is an isometry on each projected form.
The pairing calculation is supplied by the accepted duality-functor bridge. -/
def refinementFormIsometry (A : (T.duality X).Form) :
    ((quotientRefinement T X U V hUV LU LV).toDualityFunctor.mapForm
      (LU.projection.toDualityFunctor.mapForm A)).Isometry
        (LV.projection.toDualityFunctor.mapForm A) := by
  let F := parentFunctor LU.projection.toDualityFunctor
  let G := parentFunctor (quotientRefinement T X U V hUV LU LV).toDualityFunctor
  let K := parentFunctor LV.projection.toDualityFunctor
  let e := quotientRefinementComparison T X U V hUV LU LV
  let a := parentForm (T.duality X) A
  let c := F.compositionFormIsometry G a
  let d := (F.comp G).isometryOfNatIso K e.iso e.coherent a
  let z := Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.trans _ _ _
    (Submission.Lib.HS304CategoricalForms.Duality.Form.Isometry.symm _ _ c) d
  refine ⟨e.iso.app A.obj, ?_⟩
  have hhom : z.iso.hom = (e.iso.app A.obj).hom := by
    change 𝟙 _ ≫ (e.iso.app A.obj).hom = _
    exact Category.id_comp _
  have hz := z.preserves
  rw [hhom] at hz
  exact hz

/-- A character projector class lifted through the same puncture is independent
of enlarging the removed neighborhood. Both lifts remain integral. -/
theorem refinedProjectorClass_inverse (GU : LU.Germs) (GV : LV.Germs)
    (b : X.top) (hb : b ∈ U) (A : (T.duality X).Form) {Γ : Type*}
    (P : Submission.Lib.HS304CategoricalForms.SpectralProjectors
      (elementaryForm (T.localTheory.duality (puncture X b)) (restrictedForm T X b A)) Γ)
    (E : Set Γ) :
    LU.equivalence.symm (nativeProjectorClass LU.duality
      (LU.projection.toDualityFunctor.mapForm A) (GU.mapProjectors LU b hb A P) E) =
    LV.equivalence.symm (nativeProjectorClass LV.duality
      (LV.projection.toDualityFunctor.mapForm A) (GV.mapProjectors LV b (hUV hb) A P) E) := by
  let F := quotientRefinement T X U V hUV LU LV
  let e := (quotientRefinementComparison T X U V hUV LU LV).iso
  let ι := refinementFormIsometry T X U V hUV LU LV A
  let PU := GU.mapProjectors LU b hb A P
  let PV := GV.mapProjectors LV b (hUV hb) A P
  have hE : ι.iso.hom ≫ PV.projector E = F.functor.map (PU.projector E) ≫ ι.iso.hom := by
    let p : (coreRestriction T X b).obj A.obj ⟶ (coreRestriction T X b).obj A.obj :=
      P.projector E
    have hn := refinement_germ_hom T X U V hUV LU LV GU GV b hb A.obj A.obj p
    change e.inv.app A.obj ≫ F.functor.map (GU.hom b hb A.obj A.obj p) ≫ e.hom.app A.obj =
      GV.hom b (hUV hb) A.obj A.obj p at hn
    have hn' := congrArg (fun r => e.hom.app A.obj ≫ r) hn
    have hn'' : F.functor.map (GU.hom b hb A.obj A.obj p) ≫ e.hom.app A.obj =
        e.hom.app A.obj ≫ GV.hom b (hUV hb) A.obj A.obj p := by
      simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using hn'
    exact hn''.symm
  have hclass := nativeProjectorClass_transport LU.exact LV.exact F
    (LU.projection.toDualityFunctor.mapForm A) (LV.projection.toDualityFunctor.mapForm A)
    ι PU PV E hE
  have hdesc := refinementWittMap_inverse T X U V hUV LU LV
    (nativeProjectorClass LU.duality (LU.projection.toDualityFunctor.mapForm A) PU E)
  rw [show refinementWittMap T X U V hUV LU LV
      (nativeProjectorClass LU.duality (LU.projection.toDualityFunctor.mapForm A) PU E) =
      nativeProjectorClass LV.duality (LV.projection.toDualityFunctor.mapForm A) PV E
    from hclass] at hdesc
  exact hdesc.symm

end

end Submission.Lib.HS304CharacterRefinement
