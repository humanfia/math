-- The two killed-stabilization lemmas are adapted from same-tree
-- o218/x0781, commit a27641da, ConeStabilization.lean. The form-lift theorem
-- below works directly with the actual kernel model and positive cones.
import Submission.Obl.hs304_witt_localization_rows.ConeFormLift
import Submission.Obl.hs304_witt_localization_rows.ConeSumLifts
import Submission.Obl.hs304_witt_zero_stably_neutral.Presentation

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_witt_localization_rows

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Obl.hs304_witt_localization_rows.Interface

noncomputable section

universe v₁ v₂ u₁ u₂

section KilledPairing

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasBinaryBiproducts C]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [HasZeroObject B] [Pretriangulated B]
  {D : Duality C} {E : Duality B}

/-- Adding a killed summand gives the actual image of the first inclusion
as an isomorphism. -/
def killedSummandInclusionIso (F : ExactDualityFunctor D E) (X Y : C)
    (hY : IsZero (F.functor.obj Y)) : F.functor.obj X ≅ F.functor.obj (X ⊞ Y) := by
  let := F.additive
  let := F.commShift
  have : IsIso (F.functor.map (biprod.inl : X ⟶ X ⊞ Y)) :=
    ((F.functor.mapTriangle.obj (binaryBiproductTriangle X Y)).isZero₃_iff_isIso₁
      (F.distinguished _ (binaryBiproductTriangle_distinguished X Y))).mp hY
  exact asIso (F.functor.map biprod.inl)

/-- Stabilizing a source pairing on a killed object retains its actual
target pairing through the actual biproduct inclusion. -/
theorem pairing_of_killed_stabilization (F : ExactDualityFunctor D E)
    {X Y : C} (f : X ⟶ D.obj X) (g : Y ⟶ D.obj Y)
    (hY : IsZero (F.functor.obj Y)) (A : E.Form) (e : F.functor.obj X ≅ A.obj)
    (hf : F.functor.map f ≫ (F.compare X).hom =
      e.hom ≫ A.pairing.hom ≫ E.map e.hom) :
    F.functor.map (blockPairing f g) ≫ (F.compare (X ⊞ Y)).hom =
      ((killedSummandInclusionIso F X Y hY).symm ≪≫ e).hom ≫ A.pairing.hom ≫
        E.map ((killedSummandInclusionIso F X Y hY).symm ≪≫ e).hom := by
  let := F.additive
  let k := killedSummandInclusionIso F X Y hY
  have hk : k.hom = F.functor.map (biprod.inl : X ⟶ X ⊞ Y) := rfl
  have : IsIso (E.map k.hom) := by
    let := E.additive
    exact inferInstanceAs (IsIso (E.functor.map k.hom.op))
  apply (cancel_epi k.hom).mp
  apply (cancel_mono (E.map k.hom)).mp
  have hres : (biprod.inl : X ⟶ X ⊞ Y) ≫ blockPairing f g ≫ D.map biprod.inl = f := by
    rw [blockPairing_map_inl, biprod.inl_fst_assoc]
  calc
    _ = F.functor.map ((biprod.inl : X ⟶ X ⊞ Y) ≫ blockPairing f g ≫ D.map biprod.inl) ≫
        (F.compare X).hom := by
      simp only [hk, F.functor.map_comp, Category.assoc, F.naturality]
    _ = F.functor.map f ≫ (F.compare X).hom := by rw [hres]
    _ = e.hom ≫ A.pairing.hom ≫ E.map e.hom := hf
    _ = _ := by
      change _ = (k.hom ≫ (k.inv ≫ e.hom) ≫ A.pairing.hom ≫ E.map (k.inv ≫ e.hom)) ≫ E.map k.hom
      simp only [E.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← E.map_comp, k.hom_inv_id, E.map_id, Category.comp_id]

end KilledPairing

universe v₃ u₃

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DJ : Duality J} {DK : Duality K} {DQ : Duality Q}

/-- A neutral subcategory form is a positive cone on a source object killed
by the localization. The lagrangian supplies that source object explicitly. -/
theorem exists_killed_positiveCone_of_neutral
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    (hkill : ∀ Z : J, IsZero (π.functor.obj (ι.functor.obj Z)))
    (N : (neighborDuality DJ hJ).Form) (hN : N.IsNeutral) :
    ∃ (Y : K) (t : Y ⟶ DK.obj Y),
      ConeRepresentative hJ hK ι Y t N ∧ IsZero (π.functor.obj Y) := by
  obtain ⟨L⟩ := hN
  let M := nativeMapLagrangian (neighborFunctor hJ hK ι) N L
  obtain ⟨t, ht, hT, hSq⟩ :=
    Submission.Obl.hs304_contractible_open_witt_surjectivity.symmetric_morphism_of_neighbor_lagrangian
      DK hK ((neighborFunctor hJ hK ι).mapForm N) M
  refine ⟨DK.obj M.obj, t,
    ⟨(DK.eta M.obj).inv ≫ M.inclusion,
      ((neighborFunctor hJ hK ι).mapForm N).pairing.hom ≫
        (neighborDuality DK hK).map M.inclusion, ht, hT, hSq⟩, ?_⟩
  letI := DQ.additive
  have hz : IsZero (DQ.obj (π.functor.obj M.obj)) :=
    DQ.functor.map_isZero (hkill L.obj).op
  exact hz.of_iso (π.compare M.obj)

/-- A zero neighboring cone class supplies an actual original-degree lift.
Neutral stabilization stays in the specified subcategory model throughout. -/
theorem form_lift_of_zero_positiveCone_class [IsTriangulated K] [Linear ℚ K]
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    (hkill : ∀ Z : J, IsZero (π.functor.obj (ι.functor.obj Z)))
    (B : DQ.Form) {V : K} (s : V ⟶ DK.obj V)
    (e : π.functor.obj V ≅ B.obj)
    (he : π.functor.map s ≫ (π.compare V).hom =
      e.hom ≫ B.pairing.hom ≫ DQ.map e.hom)
    (C : (neighborDuality DJ hJ).Form)
    (hrep : ConeRepresentative hJ hK ι V s C)
    (hC : wittClass _ C = 0) :
    ∃ A : DK.Form, Nonempty (B.Isometry (π.mapForm A)) := by
  obtain ⟨N, M, hN, hM, hCM⟩ :=
    Submission.Obl.hs304_witt_zero_stably_neutral.Stable.neutral_sum
      (Submission.Obl.hs304_witt_zero_stably_neutral.stable_of_witt_zero hC)
  obtain ⟨f, hf⟩ := hCM
  have hCN : (Form.orthSum C N).IsNeutral :=
    Form.isNeutral_of_isometry (Form.isometryOfIsOrthogonalSum f hf) hM
  obtain ⟨Y, t, ⟨u', v', ht, hT', hSq'⟩, hY⟩ :=
    exists_killed_positiveCone_of_neutral hJ hK ι π hkill N hN
  obtain ⟨u, v, hs, hT, hSq⟩ := hrep
  obtain ⟨u'', v'', hT'', hSq''⟩ := positiveCone_sum_lift hJ hK ι s t C N
    u v u' v' hT hT' hSq hSq'
  exact form_lift_of_neutral_positiveCone hJ hK ι π hkill B (blockPairing s t)
    ((killedSummandInclusionIso π V Y hY).symm ≪≫ e)
    (pairing_of_killed_stabilization π s t hY B e he)
    (Form.orthSum C N) hCN
    ⟨u'', v'', blockPairing_symmetric s t hs ht, hT'', hSq''⟩

end

end Submission.Obl.hs304_witt_localization_rows
