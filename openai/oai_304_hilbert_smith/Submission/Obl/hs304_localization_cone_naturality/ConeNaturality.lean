-- Relocated from same-tree o249/x1216, commit0aa98c50, ConeNaturality.lean.
-- Earlier source credits below are retained.
import Submission.Obl.hs304_localization_cone_naturality.BoundaryInterface
import Submission.Obl.hs304_localization_cone_naturality.ConeFunctoriality
import Submission.Obl.hs304_localization_cone_naturality.NeighborSquare
import Submission.Obl.hs304_localization_cone_naturality.PresentationNaturality
import Submission.Obl.hs304_localization_cone_naturality.PositiveCone

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_naturality.ConeNaturality

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_localization_cone_naturality
open Submission.Obl.hs304_localization_cone_naturality.Interface
open Submission.Obl.hs304_localization_cone_naturality.BoundaryDescent
open Submission.Obl.hs304_open_core_image_duality

noncomputable section

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {J₁ : Type u₁} [Category.{v₁} J₁] [Preadditive J₁] [HasShift J₁ ℤ]
  [HasZeroObject J₁] [∀ n : ℤ, (shiftFunctor J₁ n).Additive]
  [Pretriangulated J₁] [HasBinaryBiproducts J₁]
  {K₁ : Type u₂} [Category.{v₂} K₁] [Preadditive K₁] [HasShift K₁ ℤ]
  [HasZeroObject K₁] [∀ n : ℤ, (shiftFunctor K₁ n).Additive]
  [Pretriangulated K₁] [HasBinaryBiproducts K₁]
  {Q₁ : Type u₃} [Category.{v₃} Q₁] [Preadditive Q₁] [HasShift Q₁ ℤ]
  [HasZeroObject Q₁] [∀ n : ℤ, (shiftFunctor Q₁ n).Additive]
  [Pretriangulated Q₁] [HasBinaryBiproducts Q₁]
  {J₂ : Type u₄} [Category.{v₄} J₂] [Preadditive J₂] [HasShift J₂ ℤ]
  [HasZeroObject J₂] [∀ n : ℤ, (shiftFunctor J₂ n).Additive]
  [Pretriangulated J₂] [HasBinaryBiproducts J₂]
  {K₂ : Type u₅} [Category.{v₅} K₂] [Preadditive K₂] [HasShift K₂ ℤ]
  [HasZeroObject K₂] [∀ n : ℤ, (shiftFunctor K₂ n).Additive]
  [Pretriangulated K₂] [HasBinaryBiproducts K₂]
  {Q₂ : Type u₆} [Category.{v₆} Q₂] [Preadditive Q₂] [HasShift Q₂ ℤ]
  [HasZeroObject Q₂] [∀ n : ℤ, (shiftFunctor Q₂ n).Additive]
  [Pretriangulated Q₂] [HasBinaryBiproducts Q₂]
  {DJ₁ : Duality J₁} {DK₁ : Duality K₁} {DQ₁ : Duality Q₁}
  {DJ₂ : Duality J₂} {DK₂ : Duality K₂} {DQ₂ : Duality Q₂}

/-- Pairing-compatible and shift-compatible comparison squares preserve
the complete positive boundary relation, before assuming boundary descent. -/
theorem boundaryRelation_map
    (hJ₁ : DJ₁.IsExact) (hK₁ : DK₁.IsExact)
    (hJ₂ : DJ₂.IsExact) (hK₂ : DK₂.IsExact)
    (ι₁ : ExactDualityFunctor DJ₁ DK₁) (π₁ : ExactDualityFunctor DK₁ DQ₁)
    (ι₂ : ExactDualityFunctor DJ₂ DK₂) (π₂ : ExactDualityFunctor DK₂ DQ₂)
    (gJ : ExactDualityFunctor DJ₁ DJ₂) (gK : ExactDualityFunctor DK₁ DK₂)
    (gQ : ExactDualityFunctor DQ₁ DQ₂)
    (hSqI : ∃ c : (ι₁.toDualityFunctor.comp gK.toDualityFunctor).CompatibleIso
        (gJ.toDualityFunctor.comp ι₂.toDualityFunctor),
      letI := ι₁.commShift; letI := gK.commShift;
      letI := gJ.commShift; letI := ι₂.commShift;
      NatTrans.CommShift
        (show ι₁.functor ⋙ gK.functor ⟶ gJ.functor ⋙ ι₂.functor from c.iso.hom) ℤ)
    (hSqP : ∃ c : (π₁.toDualityFunctor.comp gQ.toDualityFunctor).CompatibleIso
        (gK.toDualityFunctor.comp π₂.toDualityFunctor),
      letI := π₁.commShift; letI := gQ.commShift;
      letI := gK.commShift; letI := π₂.commShift;
      NatTrans.CommShift
        (show π₁.functor ⋙ gQ.functor ⟶ gK.functor ⋙ π₂.functor from c.iso.hom) ℤ)
    (x : WittGroup DQ₁) (y : WittGroup (neighborDuality DJ₁ hJ₁))
    (hR : BoundaryRelation hJ₁ hK₁ ι₁ π₁ x y) :
    BoundaryRelation hJ₂ hK₂ ι₂ π₂ (nativeMapWittGroup gQ x)
      (nativeMapWittGroup (neighborFunctor hJ₁ hJ₂ gJ) y) := by
  obtain ⟨cI, hcI⟩ := hSqI
  obtain ⟨cP, hcP⟩ := hSqP
  obtain ⟨B, C, V, s, e, hB, hC, ⟨u, v, hs, hT, hSq⟩, hPair⟩ := hR
  let S : PairingPresentation π₁ B := ⟨V, s, hs, e, hPair.symm⟩
  let T := PairingPresentation.mapSquare π₁ π₂ gK gQ (comparisonSymm cP) S
  let C₂ := (neighborFunctor hJ₁ hJ₂ gJ).mapForm C
  let A := (neighborFunctor hK₁ hK₂ gK).mapForm ((neighborFunctor hJ₁ hK₁ ι₁).mapForm C)
  let A₂ := (neighborFunctor hJ₂ hK₂ ι₂).mapForm C₂
  let k : A.Isometry A₂ := neighborSquareFormIsometry hJ₁ hK₁ hJ₂ hK₂
    ι₁ gK gJ ι₂ cI hcI C
  have hMapSq := positiveCone_map_square hK₁ hK₂ gK
    ((neighborFunctor hJ₁ hK₁ ι₁).mapForm C) u v hSq
  obtain ⟨hT₂, hSq₂⟩ := positiveCone_transport DK₂ hK₂ (pushedSymmetricMorphism gK s)
    A A₂ k (pushedConeSecond gK u) (pushedConeConnecting gK v)
    (pushedConeTriangle_distinguished gK s u v hT) hMapSq
  refine ⟨gQ.mapForm B, C₂, gK.functor.obj V, pushedSymmetricMorphism gK s,
    T.iso, ?_, ?_, ?_, T.preserves.symm⟩
  · rw [← hB, nativeMapWittGroup_class]
  · rw [← hC, nativeMapWittGroup_class]
  · exact ⟨pushedConeSecond gK u ≫ k.iso.hom,
      k.iso.inv ≫ pushedConeConnecting gK v,
      pushedSymmetricMorphism_symmetric gK s hs, hT₂, hSq₂⟩

/-- Boundary maps characterized by the positive relation commute with
any comparison that preserves that relation. -/
theorem boundaries_natural
    (hJ₁ : DJ₁.IsExact) (hK₁ : DK₁.IsExact)
    (hJ₂ : DJ₂.IsExact) (hK₂ : DK₂.IsExact)
    (ι₁ : ExactDualityFunctor DJ₁ DK₁) (π₁ : ExactDualityFunctor DK₁ DQ₁)
    (ι₂ : ExactDualityFunctor DJ₂ DK₂) (π₂ : ExactDualityFunctor DK₂ DQ₂)
    (gJ : ExactDualityFunctor DJ₁ DJ₂) (gQ : ExactDualityFunctor DQ₁ DQ₂)
    (hR : ∀ x y, BoundaryRelation hJ₁ hK₁ ι₁ π₁ x y →
      BoundaryRelation hJ₂ hK₂ ι₂ π₂ (nativeMapWittGroup gQ x)
        (nativeMapWittGroup (neighborFunctor hJ₁ hJ₂ gJ) y))
    (δ₁ : WittGroup DQ₁ →+ WittGroup (neighborDuality DJ₁ hJ₁))
    (δ₂ : WittGroup DQ₂ →+ WittGroup (neighborDuality DJ₂ hJ₂))
    (hδ₁ : IsBoundary hJ₁ hK₁ ι₁ π₁ δ₁)
    (hδ₂ : IsBoundary hJ₂ hK₂ ι₂ π₂ δ₂) (x : WittGroup DQ₁) :
    nativeMapWittGroup (neighborFunctor hJ₁ hJ₂ gJ) (δ₁ x) =
      δ₂ (nativeMapWittGroup gQ x) :=
  ((hδ₂ _ _).mp (hR x (δ₁ x) ((hδ₁ x (δ₁ x)).mpr rfl))).symm

end

end Submission.Obl.hs304_localization_cone_naturality.ConeNaturality
