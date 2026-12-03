import Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel
import Submission.Obl.hs304_sheet_projector_conjugacy.CharacterIndex

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures.PinnedProjectorLaws

-- The explicit additive-transport formulation for zero and addition also
-- follows o004/x1206, dd08984c, NativeBooleanProjectors.lean in this LOT tree.

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Obl.hs304_native_character_projectors_of_generator
open Submission.Obl.hs304_native_character_projectors_of_generator.NativeModel

noncomputable section

local instance pinnedLawDerived (Z : TopCat.{0}) :
    HasDerivedCategory (RealSheaf Z) := derivedChoice Z
local instance pinnedLawLocal {Z : TestSpace} (L : LocalCategoryData Z) :
    L.objects.IsTriangulated := L.triangulated
local instance pinnedLawT2 (Z : TestSpace) : T2Space Z.top := testT2 Z

variable {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top))
    [IsIso (planeCoefficientMap T)] [IsIso C.orbitUnit] [IsIso (C.kappa T X t)]

local instance : AddAction (PadicInt p) (OnePoint C.W) := C.compactAction
local instance : ContinuousVAdd (PadicInt p) (OnePoint C.W) := C.continuousCompactAction
local instance : MetrizableSpace (OnePoint C.W) := C.metrizable

/-- Reuse the accepted proper-image comparison for the literal native family. -/
theorem as_proper (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeProjector T C X t E = (nativeProperIso T C X t).hom ≫
      DerivedCharacter.properLocalProjector (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t)
        (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t)
        (Chart.complexRoot '' E) ≫ (nativeProperIso T C X t).inv := by
  exact (nativeProjector_eq T C X t E).trans
    (nativeProperProjector_eq T C X t (Chart.complexRoot '' E)).symm

private abbrev localP (E : Set (CommGroup.primaryComponent Circle p)) :=
  DerivedCharacter.properLocalProjector (X := OnePoint C.W)
    (TopCat.ofHom t) (puncturedInclusion C X t)
    (T.localData (puncture X (t C.infinity))).objects (properObject_mem T C X t)
    (Chart.complexRoot '' E)

/-- Idempotence requires no pairing-preservation hypothesis. -/
theorem idempotent (E : Set (CommGroup.primaryComponent Circle p)) :
    nativeProjector T C X t E ≫ nativeProjector T C X t E =
      nativeProjector T C X t E := by
  have h : localP T C X t E ≫ localP T C X t E = localP T C X t E := by
    apply (T.localData (puncture X (t C.infinity))).objects.ι.map_injective
    change DerivedCharacter.properProjector (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t) (Chart.complexRoot '' E) ≫
      DerivedCharacter.properProjector (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t) (Chart.complexRoot '' E) = _
    exact DerivedCharacter.properProjector_idempotent _ _ _
  rw [as_proper T C X t E]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun f => (nativeProperIso T C X t).hom ≫ f ≫
      (nativeProperIso T C X t).inv) h

theorem empty : nativeProjector T C X t ∅ = 0 := by
  have h : localP T C X t ∅ = 0 := by
    apply (T.localData (puncture X (t C.infinity))).objects.ι.map_injective
    change DerivedCharacter.properProjector _ _ (Chart.complexRoot '' ∅) = 0
    rw [Set.image_empty, DerivedCharacter.properProjector_empty]
  let P := (T.localData (puncture X (t C.infinity))).objects
  let M := DerivedCharacter.transportEnd (𝟭 P.FullSubcategory) (nativeProperIso T C X t)
  have hm : M (localP T C X t ∅) = nativeProjector T C X t ∅ :=
    nativeProperProjector_eq T C X t _
  exact hm.symm.trans ((congrArg M h).trans M.map_zero)

theorem univ : nativeProjector T C X t Set.univ = 𝟙 _ := by
  have hs : Chart.complexRoot (p := p) '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact Set.range_eq_univ.mpr
      Submission.Obl.hs304_sheet_projector_conjugacy.complexRootEquiv.surjective
  have h : localP T C X t Set.univ = 𝟙 _ := by
    apply (T.localData (puncture X (t C.infinity))).objects.ι.map_injective
    change DerivedCharacter.properProjector _ _ (Chart.complexRoot '' Set.univ) = 𝟙 _
    rw [hs, DerivedCharacter.properProjector_univ]
  rw [as_proper]
  change (nativeProperIso T C X t).hom ≫ localP T C X t Set.univ ≫
    (nativeProperIso T C X t).inv = 𝟙 _
  rw [h, Category.id_comp, Iso.hom_inv_id]

private theorem image_disjoint {E F : Set (CommGroup.primaryComponent Circle p)}
    (hEF : Disjoint E F) : Disjoint (Chart.complexRoot '' E) (Chart.complexRoot '' F) := by
  exact Set.disjoint_image_iff
    Submission.Obl.hs304_sheet_projector_conjugacy.complexRootEquiv.injective |>.mpr hEF

theorem union (E F : Set (CommGroup.primaryComponent Circle p)) (hEF : Disjoint E F) :
    nativeProjector T C X t (E ∪ F) =
      nativeProjector T C X t E + nativeProjector T C X t F := by
  have h : localP T C X t (E ∪ F) = localP T C X t E + localP T C X t F := by
    apply (T.localData (puncture X (t C.infinity))).objects.ι.map_injective
    rw [Functor.map_add]
    change DerivedCharacter.properProjector _ _ (Chart.complexRoot '' (E ∪ F)) =
      DerivedCharacter.properProjector _ _ (Chart.complexRoot '' E) +
        DerivedCharacter.properProjector _ _ (Chart.complexRoot '' F)
    rw [Set.image_union, DerivedCharacter.properProjector_union _ _ _ _ (image_disjoint hEF)]
  let P := (T.localData (puncture X (t C.infinity))).objects
  let M := DerivedCharacter.transportEnd (𝟭 P.FullSubcategory) (nativeProperIso T C X t)
  have hm (G : Set (CommGroup.primaryComponent Circle p)) :
      M (localP T C X t G) = nativeProjector T C X t G :=
    nativeProperProjector_eq T C X t _
  calc
    _ = M (localP T C X t (E ∪ F)) := (hm _).symm
    _ = M (localP T C X t E + localP T C X t F) := congrArg M h
    _ = M (localP T C X t E) + M (localP T C X t F) := M.map_add _ _
    _ = _ := congrArg₂ (· + ·) (hm E) (hm F)

theorem orthogonal (E F : Set (CommGroup.primaryComponent Circle p))
    (hEF : Disjoint E F) :
    nativeProjector T C X t E ≫ nativeProjector T C X t F = 0 := by
  have h : localP T C X t E ≫ localP T C X t F = 0 := by
    apply (T.localData (puncture X (t C.infinity))).objects.ι.map_injective
    change DerivedCharacter.properProjector (X := OnePoint C.W)
      (TopCat.ofHom t) (puncturedInclusion C X t) (Chart.complexRoot '' E) ≫
      DerivedCharacter.properProjector (X := OnePoint C.W)
        (TopCat.ofHom t) (puncturedInclusion C X t) (Chart.complexRoot '' F) = 0
    exact DerivedCharacter.properProjector_orthogonal _ _ _ _ (image_disjoint hEF)
  rw [as_proper, as_proper]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, zero_comp, comp_zero] using
    congrArg (fun f => (nativeProperIso T C X t).hom ≫ f ≫
      (nativeProperIso T C X t).inv) h

end
end Submission.Obl.hs304_concrete_character_measures.PinnedProjectorLaws
