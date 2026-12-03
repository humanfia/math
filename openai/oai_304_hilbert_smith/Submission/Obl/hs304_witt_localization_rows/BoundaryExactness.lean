import Submission.Obl.hs304_witt_localization_rows.ConeStabilization
import Submission.Obl.hs304_witt_localization_rows.ConeLifts
import Submission.Obl.hs304_witt_localization_rows.BoundaryRange
import Submission.Obl.hs304_witt_localization_rows.SourceExactness

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_witt_localization_rows.BoundaryExactnessProof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304SemialgebraicWitt Submission.Lib.HS304WittKernel
open Submission.Obl.hs304_witt_localization_rows
open Submission.Obl.hs304_witt_localization_rows.Interface

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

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

/-- The boundary graph vanishes on every actual source form. -/
theorem boundary_source_zero [Linear ℚ K]
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hker : π.functor.kernel ≤ ι.functor.essImage)
    (δ : WittGroup DQ →+ WittGroup (neighborDuality DJ hJ))
    (hδ : IsBoundary hJ hK ι π δ) (A : DK.Form) :
    δ (wittClass DQ (π.mapForm A)) = 0 := by
  obtain ⟨C, u, v, hT, hSq⟩ := exists_positiveCone_lift hJ hK ι π hker
    A.pairing.hom A.symmetric (by infer_instance)
  have hCzero : IsZero C.obj := by
    have hz : IsZero (ι.functor.obj C.obj) :=
      (Triangle.mk A.pairing.hom u v).isZero₃_of_isIso₁ hT
        (by change IsIso A.pairing.hom; infer_instance)
    letI := ι.additive
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ι.functor.map_injective
    rw [ι.functor.map_id, ι.functor.map_zero]
    exact hz.eq_of_src _ _
  apply (hδ _ 0).mp
  refine ⟨π.mapForm A, C, A.obj, A.pairing.hom, Iso.refl _, rfl,
    Submission.Obl.hs304_open_support_witt_exactness.class_of_isZero _ C hCzero,
    ⟨u, v, A.symmetric, hT, hSq⟩, ?_⟩
  simp [DualityFunctor.mapForm]

/-- Exactness at the quotient Witt group follows from the complete boundary
graph and actual neutral stabilization of zero cone classes. -/
theorem boundary_exactness [IsTriangulated K] [Linear ℚ K]
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hker : π.functor.kernel ≤ ι.functor.essImage)
    (hkill : ∀ Z : J, IsZero (π.functor.obj (ι.functor.obj Z)))
    (δ : WittGroup DQ →+ WittGroup (neighborDuality DJ hJ))
    (hδ : IsBoundary hJ hK ι π δ) :
    Function.Exact (nativeMapWittGroup π) δ := by
  intro x
  constructor
  · intro hx
    obtain ⟨B, C, V, s, e, hB, hC, hrep, hPair⟩ := (hδ x 0).mpr hx
    obtain ⟨A, ⟨f⟩⟩ := form_lift_of_zero_positiveCone_class hJ hK ι π hkill
      B s e hPair.symm C hrep hC
    refine ⟨wittClass DK A, ?_⟩
    rw [nativeMapWittGroup_class, ← hB]
    exact (nativeWittClass_isometry DQ f).symm
  · rintro ⟨y, rfl⟩
    obtain ⟨A, rfl⟩ := wittClass_surjective DK y
    rw [nativeMapWittGroup_class]
    exact boundary_source_zero hJ hK ι π hker δ hδ A

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X

/-- Under the original embedding and localization hypotheses, any map with
the positive boundary graph has quotient exactness and the intrinsic range. -/
theorem boundary_properties_of_embedding
    (X : TopCat.{0}) (E : K ⥤ Ambient X)
    [E.CommShift ℤ] [E.Additive] [E.IsTriangulated] [E.Full] [E.Faithful]
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hι : ∀ (Y : K) (Z : J), Nonempty (Retract Y (ι.functor.obj Z)) → ι.functor.essImage Y)
    [π.functor.IsLocalization ι.functor.essImage.trW]
    (δ : WittGroup DQ →+ WittGroup (neighborDuality DJ hJ))
    (hδ : IsBoundary hJ hK ι π δ) :
    Function.Exact (nativeMapWittGroup π) δ ∧
      Submission.Lib.HS304PoleRowInputs.BoundaryRange hJ hK ι δ := by
  letI := linearOfFullyFaithful E ℝ
  letI := Submission.Obl.hs304_localization_witt_kernel_forms.rationalLinear K
  letI := IsTriangulated.of_fully_faithful_triangulated_functor E
  letI := ι.additive
  letI := ι.commShift
  letI : ι.functor.IsTriangulated := ⟨ι.distinguished⟩
  letI := π.additive
  letI := π.commShift
  letI : π.functor.IsTriangulated := ⟨π.distinguished⟩
  letI := essImage_stableUnderRetracts ι.functor hι
  have hker : π.functor.kernel ≤ ι.functor.essImage :=
    (localization_kernel_eq π.functor ι.functor.essImage).le
  have hkill (Z : J) : IsZero (π.functor.obj (ι.functor.obj Z)) :=
    le_kernel_of_isLocalization π.functor ι.functor.essImage _ ⟨Z, ⟨Iso.refl _⟩⟩
  exact ⟨boundary_exactness hJ hK ι π hker hkill δ hδ,
    BoundaryRangeProof.boundary_range hJ hK ι π hkill δ hδ⟩

end

end Submission.Obl.hs304_witt_localization_rows.BoundaryExactnessProof
