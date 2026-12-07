import Submission.Obl.hs304_reduced_stage_chain.NativeFlattenInclusion

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_reduced_stage_chain

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304PoleRowInputs Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

section Generic

variable {J K J' K' : Type*}
  [Category* J] [Category* K] [Category* J'] [Category* K']
  [Preadditive J] [Preadditive K] [Preadditive J'] [Preadditive K']
  [HasShift J ℤ] [HasShift K ℤ] [HasShift J' ℤ] [HasShift K' ℤ]
  [HasZeroObject J] [HasZeroObject K] [HasZeroObject J'] [HasZeroObject K']
  [∀ n : ℤ, (shiftFunctor J n).Additive] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [∀ n : ℤ, (shiftFunctor J' n).Additive] [∀ n : ℤ, (shiftFunctor K' n).Additive]
  [Pretriangulated J] [Pretriangulated K] [Pretriangulated J'] [Pretriangulated K']
  [HasBinaryBiproducts J] [HasBinaryBiproducts K]
  [HasBinaryBiproducts J'] [HasBinaryBiproducts K']
  {DJ : Duality J} {DK : Duality K} {DJ' : Duality J'} {DK' : Duality K'}

/-- Transport an actual-neutral boundary range through its actual exact
equivalence square, retaining the specified additive equivalence forward. -/
theorem neutralImageRange_transport
    (i : ExactDualityFunctor DJ DK) (i' : ExactDualityFunctor DJ' DK')
    (F : ExactDualityFunctor DJ DJ') (G : ExactDualityFunctor DK DK')
    [F.functor.IsEquivalence] [G.functor.IsEquivalence]
    (square : ∀ A : DJ.Form,
      (i'.mapForm (F.mapForm A)).Isometry (G.mapForm (i.mapForm A)))
    (e : WittGroup DJ ≃+ WittGroup DJ')
    (he : ∀ x, e x = nativeMapWittGroup F x)
    {Q : Type*} [AddCommGroup Q] (δ : Q →+ WittGroup DJ)
    (range : ∀ x, x ∈ δ.range ↔ x ∈ neutralImageClasses i) :
    ∀ x, x ∈ (e.toAddMonoidHom.comp δ).range ↔ x ∈ neutralImageClasses i' := by
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  have hn : e y ∈ neutralImageClasses i' ↔ y ∈ neutralImageClasses i := by
    rw [he]
    exact neutralImageClasses_iff_of_equivalences i i' F G square y
  rw [hn, ← range y]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, e.injective hq⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, rfl⟩

end Generic

local instance boundaryTransportFurther {j : ℕ} (s : Bool)
    (W U : Set (TestSpace.sphere (2 * j + 3)).top) :
    (furtherNativeSupport (j := j) s W U).IsTriangulated :=
  furtherNativeSupportTriangulated _ _ _

variable {j : ℕ} (T : Geometry j) (hT : SemialgebraicDuality T)
  (s : Bool) (W U : Set (TestSpace.sphere (2 * j + 3)).top) (m : ℕ)

/-- The intrinsic range supplied by LocalizationRows becomes precisely
the actual-neutral image range of the direct next-degree native inclusion. -/
theorem nativeSupportBoundaryRange {Q : Type*} [AddCommGroup Q]
    (δ : Q →+ WittGroup (neighborDuality
      (SupportDuality.restrictedDuality (nativeDuality T hT s W m)
        (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m))
      (Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
        (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
        (furtherNativeSupport_dual T hT s W U m))))
    (range : BoundaryRange
      (Verdier.coverRestricted_isExact (nativeDuality T hT s W m)
        (nativeDuality_exact T hT s W m) (furtherNativeSupport (j := j) s W U)
        (furtherNativeSupport_dual T hT s W U m))
      (nativeDuality_exact T hT s W m)
      (SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
        (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)) δ) :
    ∀ x, x ∈ ((nativeSupportNeighborFlattenWittEquivalence T hT s W U m).toAddMonoidHom.comp δ).range ↔
      x ∈ neutralImageClasses (nativeNested T hT
        (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W)
          (le_refl _) Set.inter_subset_left) (m + 1)) := by
  let hW := nativeDuality_exact T hT s W m
  let hP := Verdier.coverRestricted_isExact (nativeDuality T hT s W m) hW
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)
  let I := SupportDuality.restrictedExactInclusion (nativeDuality T hT s W m)
    (furtherNativeSupport (j := j) s W U) (furtherNativeSupport_dual T hT s W U m)
  let i := neighborFunctor hP hW I
  let i' := nativeNested T hT
    (nativeProp_mono (s := s) (s' := s) (W := W ∩ U) (W' := W)
      (le_refl _) Set.inter_subset_left) (m + 1)
  let F := nativeSupportNeighborFlattenFunctor T hT W U m s
  let G := nativeNeighborFunctor T hT s W m
  haveI : F.functor.IsEquivalence := by
    haveI : (nativeSupportFlattenFunctor T hT s W U m).functor.IsEquivalence :=
      nativeSupportFlatten_isEquivalence T hT s W U m
    change ((nativeSupportFlattenFunctor T hT s W U m).functor ⋙
      𝟭 (NativeCat j s (W ∩ U))).IsEquivalence
    infer_instance
  haveI : G.functor.IsEquivalence := by
    change (𝟭 (NativeCat j s W)).IsEquivalence
    infer_instance
  exact neutralImageRange_transport i i' F G
    (nativeFormSquareIsometry F i' i G (nativeSupportNeighborFlattenInclusionComparison T hT s W U m))
    (nativeSupportNeighborFlattenWittEquivalence T hT s W U m)
    (nativeSupportNeighborFlattenWittEquivalence_apply T hT s W U m) δ range

end
end Submission.Obl.hs304_reduced_stage_chain
