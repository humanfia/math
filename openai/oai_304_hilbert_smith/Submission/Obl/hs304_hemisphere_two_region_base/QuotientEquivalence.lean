-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/QuotientEquivalence.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.Verdier.Native
import Submission.Obl.hs304_hemisphere_two_region_base.NativeWittEquivalence
import Submission.Lib.HS304PoleRowInputs

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false

/-!
# A complementary subcategory is equivalent to the Verdier quotient

Let `P` and `Q` be triangulated subcategories of `C` with only zero objects in common,
such that every object of `C` is a biproduct of a `P`-object and a `Q`-object, and the
pair is cover cofinal. If `ι : C_U → C` is fully faithful with essential image `Q`, then
`C_U → C → C/P` is an equivalence, so its Witt map is bijective. Forms on `P`-objects
die in the quotient.
-/

namespace Submission.Obl.hs304_hemisphere_two_region_base

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304PoleRowInputs Submission.Obl.hs304_open_core_image_duality
open scoped ZeroObject

noncomputable section

theorem isZero_biprod {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {X Y : C} (hX : IsZero X) (hY : IsZero Y) : IsZero (X ⊞ Y) := by
  rw [IsZero.iff_id_eq_zero, ← biprod.total, hX.eq_of_tgt (biprod.fst : X ⊞ Y ⟶ X) 0,
    hY.eq_of_tgt (biprod.snd : X ⊞ Y ⟶ Y) 0, zero_comp, zero_comp, add_zero]

/-- A form on a zero object has zero class. -/
theorem wittClass_eq_zero_of_isZero {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasBinaryBiproducts C] (D : Duality C) (A : D.Form) (h : IsZero A.obj) :
    wittClass D A = 0 := by
  have hsum : A.IsOrthogonalSum A A :=
    ⟨h.iso (isZero_biprod h h), h.eq_of_src _ _⟩
  have hc := nativeWittClass_orthogonal D hsum
  exact (add_eq_left.mp hc.symm)

section Quotient

variable {C : Type 1} [Category.{1} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [HasBinaryBiproducts C]
  (D : Duality C) (hD : D.IsExact)
  (P Q : ObjectProperty C) [P.IsTriangulated] [Q.IsTriangulated]
  (hP : ∀ X, P X → P (D.obj X))

local instance quotientEquivLocalization :
    (Verdier.nativeQuotientFunctor P D hD hP).functor.IsLocalization P.trW := by
  change P.trW.Q.IsLocalization P.trW
  infer_instance

/-- The Verdier quotient kills the objects of `P`. -/
theorem quotient_isZero (X : C) (hX : P X) :
    IsZero ((Verdier.nativeQuotientFunctor P D hD hP).functor.obj X) := by
  let π := (Verdier.nativeQuotientFunctor P D hD hP).functor
  have hw : P.trW (0 : (0 : C) ⟶ X) := by
    refine ⟨X, 𝟙 X, 0, ?_, hX⟩
    exact isomorphic_distinguished _ (contractible_distinguished₁ X) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp))
  have : IsIso (π.map (0 : (0 : C) ⟶ X)) := Localization.inverts π P.trW _ hw
  let := (Verdier.nativeQuotientFunctor P D hD hP).additive
  exact (π.map_isZero (isZero_zero C)).of_iso (asIso (π.map (0 : (0 : C) ⟶ X))).symm

variable {CU : Type 1} [Category.{1} CU] [Preadditive CU] [HasShift CU ℤ]
  [HasZeroObject CU] [∀ n : ℤ, (shiftFunctor CU n).Additive]
  [Pretriangulated CU] [HasBinaryBiproducts CU]
  {DU : Duality CU} (ιU : ExactDualityFunctor DU D) [ιU.functor.Full] [ιU.functor.Faithful]

/-- Forms on objects of `P` die in the quotient. -/
theorem quotient_class_zero (hVP : ∀ X : CU, P (ιU.functor.obj X)) (x : WittGroup DU) :
    nativeMapWittGroup (composeExact ιU (Verdier.nativeQuotientFunctor P D hD hP)) x = 0 := by
  obtain ⟨A, rfl⟩ := Submission.Lib.HS304WittKernel.wittClass_surjective DU x
  rw [nativeMapWittGroup_class]
  exact wittClass_eq_zero_of_isZero _ _ (quotient_isZero D hD P hP _ (hVP A.obj))

/-- A fully faithful functor with image `Q`, complementary to `P`, becomes an equivalence
onto the Verdier quotient by `P`. -/
theorem quotient_comp_isEquivalence
    (hPQ : ∀ X, P X → Q X → IsZero X)
    (hUQ : ∀ X : CU, Q (ιU.functor.obj X))
    (split : ∀ Y : C, ∃ (Z : C) (X : CU), P Z ∧ Nonempty (Y ≅ Z ⊞ ιU.functor.obj X))
    (cofinal : CoverCofinal C P Q) :
    (composeExact ιU (Verdier.nativeQuotientFunctor P D hD hP)).functor.IsEquivalence := by
  let π := (Verdier.nativeQuotientFunctor P D hD hP).functor
  let F₀ : Q.FullSubcategory ⥤ P.trW.Localization := Q.ι ⋙ π
  have hloc : (𝟭 Q.FullSubcategory).IsLocalization (P.inverseImage Q.ι).trW := by
    apply Functor.IsLocalization.for_id
    intro A B f hf
    obtain ⟨Z, g, h, hT, hZ⟩ := hf
    have hZ0 : IsZero Z := by
      have h0 : IsZero (Q.ι.obj Z) := hPQ _ hZ Z.property
      rw [IsZero.iff_id_eq_zero]
      apply Q.ι.map_injective
      rw [Q.ι.map_id, Q.ι.map_zero]
      exact h0.eq_of_src _ _
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ0
  obtain ⟨hfull, hfaith, -⟩ := cofinal Q.FullSubcategory P.trW.Localization (𝟭 _) P.trW.Q F₀
    hloc inferInstance ⟨Functor.leftUnitor F₀⟩
  have hG : (composeExact ιU (Verdier.nativeQuotientFunctor P D hD hP)).functor =
      Q.lift ιU.functor hUQ ⋙ F₀ := rfl
  have hess : (composeExact ιU (Verdier.nativeQuotientFunctor P D hD hP)).functor.EssSurj := by
    constructor
    intro Y
    obtain ⟨Y', ⟨e⟩⟩ := (Localization.essSurj π P.trW).mem_essImage Y
    obtain ⟨Z, X, hZ, ⟨f⟩⟩ := split Y'
    have hw : P.trW (biprod.snd : Z ⊞ ιU.functor.obj X ⟶ ιU.functor.obj X) :=
      ⟨_, _, _, rot_of_distTriang _ (binaryBiproductTriangle_distinguished Z (ιU.functor.obj X)),
        P.le_shift 1 Z hZ⟩
    have : IsIso (π.map (biprod.snd : Z ⊞ ιU.functor.obj X ⟶ ιU.functor.obj X)) :=
      Localization.inverts π P.trW _ hw
    exact ⟨X, ⟨(asIso (π.map biprod.snd)).symm ≪≫ π.mapIso f.symm ≪≫ e⟩⟩
  rw [hG] at hess ⊢
  exact { faithful := inferInstance, full := inferInstance, essSurj := hess }

end Quotient

end
end Submission.Obl.hs304_hemisphere_two_region_base
