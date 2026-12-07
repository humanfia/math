import Submission.Obl.hs304_witt_localization_rows.BoundaryInterface
import Submission.Obl.hs304_witt_localization_rows.ConeLifts
import Submission.Obl.hs304_witt_localization_rows.CommonRefinement
import Submission.Obl.hs304_open_support_witt_exactness.FormsBridge
import Submission.Obl.hs304_localization_neutral_form_lift.NeutralLift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_witt_localization_rows.BoundaryDescent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_witt_localization_rows
open Submission.Obl.hs304_witt_localization_rows.Interface

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K] [Linear ℚ K]
  {Q : Type u₃} [Category.{v₃} Q] [Preadditive Q] [HasShift Q ℤ]
  [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive]
  [Pretriangulated Q] [HasBinaryBiproducts Q]
  {DJ : Duality J} {DK : Duality K} {DQ : Duality Q}
  (hJ : DJ.IsExact) (hK : DK.IsExact)
  (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)

/-- A possibly singular symmetric source pairing presenting an actual quotient form. -/
structure PairingPresentation (B : DQ.Form) where
  obj : K
  morphism : obj ⟶ DK.obj obj
  symmetric : morphism = (DK.eta obj).hom ≫ DK.map morphism
  iso : π.functor.obj obj ≅ B.obj
  preserves : π.functor.map morphism ≫ (π.compare obj).hom =
    iso.hom ≫ B.pairing.hom ≫ DQ.map iso.hom

/-- Change the quotient form by an actual isometry without changing the source pairing. -/
def PairingPresentation.ofIsometry {B C : DQ.Form}
    (S : PairingPresentation π B) (e : B.Isometry C) : PairingPresentation π C where
  obj := S.obj
  morphism := S.morphism
  symmetric := S.symmetric
  iso := S.iso ≪≫ e.iso
  preserves := by
    rw [S.preserves]
    change S.iso.hom ≫ B.pairing.hom ≫ DQ.map S.iso.hom =
      (S.iso.hom ≫ e.iso.hom) ≫ C.pairing.hom ≫ DQ.map (S.iso.hom ≫ e.iso.hom)
    rw [← e.preserves]
    simp only [Duality.map_comp, Category.assoc]

/-- A presentation together with an actual neighboring cone in the subcategory. -/
structure ConeDatum (B : DQ.Form) where
  presentation : PairingPresentation π B
  cone : (neighborDuality DJ hJ).Form
  represents : ConeRepresentative hJ hK ι presentation.obj presentation.morphism cone

variable [ι.functor.Full] [ι.functor.Faithful]
  (hker : π.functor.kernel ≤ ι.functor.essImage)
  (W : MorphismProperty K) [W.HasRightCalculusOfFractions] [π.functor.IsLocalization W]

include hker W in
/-- Every form has actual presentation and cone data. -/
theorem exists_coneDatum (B : DQ.Form) : Nonempty (ConeDatum hJ hK ι π B) := by
  obtain ⟨V, s, A, e, u, v, hs, hT, hA, he⟩ :=
    exists_positiveCone_presentation hJ hK ι π hker W B
  exact ⟨{ presentation := ⟨V, s, hs, e, he⟩
           cone := A
           represents := ⟨u, v, hs, hT, hA⟩ }⟩

variable (hInv : ConePullbackInvariant hJ hK ι π)

include hker W hInv in
/-- Denominator invariance implies independence of the source pairing, its
quotient isomorphism, and the actual neighboring cone. -/
theorem coneClass_independent (B : DQ.Form)
    (S T : PairingPresentation π B)
    (A A' : (neighborDuality DJ hJ).Form)
    (hA : ConeRepresentative hJ hK ι S.obj S.morphism A)
    (hA' : ConeRepresentative hJ hK ι T.obj T.morphism A') :
    wittClass _ A = wittClass _ A' := by
  obtain ⟨Z, r, r', hr, hr', hEq, _⟩ := common_pairing_refinement
    π.toDualityFunctor W B S.morphism T.morphism S.iso T.iso S.preserves T.preserves
  have hsπ := Submission.Obl.hs304_contractible_open_witt_surjectivity.mapped_pairing_isIso
    π.toDualityFunctor S.morphism B S.iso S.preserves
  have htπ := Submission.Obl.hs304_contractible_open_witt_surjectivity.mapped_pairing_isIso
    π.toDualityFunctor T.morphism B T.iso T.preserves
  let q := r ≫ S.morphism ≫ DK.map r
  have hq : q = (DK.eta Z).hom ≫ DK.map q :=
    Submission.Obl.hs304_contractible_open_witt_surjectivity.symmetric_pairing_pullback
      S.morphism S.symmetric r
  letI := hr
  letI := hsπ
  letI : IsIso (π.functor.map (DK.map r)) :=
    (NatIso.isIso_map_iff π.comparison r.op).mpr (by dsimp; infer_instance)
  have hqπ : IsIso (π.functor.map q) := by
    dsimp only [q]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  obtain ⟨C, u, v, hT, hC⟩ := exists_positiveCone_lift hJ hK ι π hker q hq hqπ
  have hrep : ConeRepresentative hJ hK ι Z q C := ⟨u, v, hq, hT, hC⟩
  have hrep' : ConeRepresentative hJ hK ι Z (r' ≫ T.morphism ≫ DK.map r') C := by
    simpa only [q, hEq] using hrep
  exact (hInv S.obj Z r S.morphism A C hr hsπ hA hrep).trans
    (hInv T.obj Z r' T.morphism A' C hr' htπ hA' hrep').symm

/-- Choose one actual presentation and one actual positive cone for each form. -/
def chosenDatum (B : DQ.Form) : ConeDatum hJ hK ι π B :=
  Classical.choice (exists_coneDatum hJ hK ι π hker W B)

/-- The neighboring subcategory class of that cone. -/
def formValue (B : DQ.Form) : WittGroup (neighborDuality DJ hJ) :=
  wittClass _ (chosenDatum hJ hK ι π hker W B).cone

include hInv in
/-- Every presentation computes the same class. -/
theorem formValue_compute (B : DQ.Form) (S : PairingPresentation π B)
    (A : (neighborDuality DJ hJ).Form)
    (hA : ConeRepresentative hJ hK ι S.obj S.morphism A) :
    formValue hJ hK ι π hker W B = wittClass _ A :=
  coneClass_independent hJ hK ι π hker W hInv B
    (chosenDatum hJ hK ι π hker W B).presentation S
    (chosenDatum hJ hK ι π hker W B).cone A
    (chosenDatum hJ hK ι π hker W B).represents hA

include hInv in
/-- Isometric quotient forms have the same positive-cone value. -/
theorem formValue_isometry (B C : DQ.Form) (e : B.Isometry C) :
    formValue hJ hK ι π hker W B = formValue hJ hK ι π hker W C := by
  let S := chosenDatum hJ hK ι π hker W B
  exact (formValue_compute hJ hK ι π hker W hInv C
    (PairingPresentation.ofIsometry π S.presentation e) S.cone S.represents).symm

include hInv in
/-- An actual source form has zero boundary value: its nonsingular source
pairing has a zero cone, and faithfulness reflects the zero cone object. -/
theorem formValue_of_source (A : DK.Form) :
    formValue hJ hK ι π hker W (π.mapForm A) = 0 := by
  let S : PairingPresentation π (π.mapForm A) := {
    obj := A.obj
    morphism := A.pairing.hom
    symmetric := A.symmetric
    iso := Iso.refl _
    preserves := by simp [DualityFunctor.mapForm] }
  obtain ⟨C, u, v, hT, hC⟩ := exists_positiveCone_lift hJ hK ι π hker
    A.pairing.hom A.symmetric (by infer_instance)
  have hCzero : IsZero C.obj := by
    have hz : IsZero (ι.functor.obj C.obj) :=
      (Triangle.mk A.pairing.hom u v).isZero₃_of_isIso₁ hT (by change IsIso A.pairing.hom; infer_instance)
    letI := ι.additive
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ι.functor.map_injective
    rw [ι.functor.map_id, ι.functor.map_zero]
    exact hz.eq_of_src _ _
  exact (formValue_compute hJ hK ι π hker W hInv (π.mapForm A) S C
    ⟨u, v, A.symmetric, hT, hC⟩).trans
    (Submission.Obl.hs304_open_support_witt_exactness.class_of_isZero _ C hCzero)

include hInv in
/-- Actual neutral forms lift through the localization, so the cone value
vanishes on the neutral relation of the Witt presentation. -/
theorem formValue_neutral (B : DQ.Form) (hB : B.IsNeutral) :
    formValue hJ hK ι π hker W B = 0 := by
  obtain ⟨A, _hA, ⟨e⟩⟩ :=
    Submission.Obl.hs304_localization_neutral_form_lift.neutral_form_lift π hK W B hB
  exact (formValue_isometry hJ hK ι π hker W hInv (π.mapForm A) B e).symm.trans
    (formValue_of_source hJ hK ι π hker W hInv A)

end

end Submission.Obl.hs304_witt_localization_rows.BoundaryDescent
