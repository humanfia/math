-- Adapted from this LOT tree, o249, session x1216, commit 9be79359018cffe3687963e25a2ca422ecae6215,
-- Submission/Obl/hs304_witt_localization_rows/ConeSumLifts.lean. Earlier source credits are retained below.
import Submission.Obl.hs304_localization_cone_pullback.PositiveCone
import Submission.Obl.hs304_localization_cone_pullback.ConeSums
import Submission.Obl.hs304_shift_dense_double_relation_reflection.PreimageClass

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe v₁ v₂ u₁ u₂

variable {J : Type u₁} [Category.{v₁} J] [Preadditive J] [HasShift J ℤ]
  [HasZeroObject J] [∀ n : ℤ, (shiftFunctor J n).Additive]
  [Pretriangulated J] [HasBinaryBiproducts J]
  {K : Type u₂} [Category.{v₂} K] [Preadditive K] [HasShift K ℤ]
  [HasZeroObject K] [∀ n : ℤ, (shiftFunctor K n).Additive]
  [Pretriangulated K] [HasBinaryBiproducts K]
  {DJ : Duality J} {DK : Duality K}

/-- The sum of actual subcategory cone forms represents the cone of the
block-diagonal symmetric morphism, with its actual image pairing. -/
theorem positiveCone_sum_lift (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) {V W : K}
    (s : V ⟶ DK.obj V) (t : W ⟶ DK.obj W)
    (A B : (neighborDuality DJ hJ).Form)
    (u : DK.obj V ⟶ ι.functor.obj A.obj)
    (v : ι.functor.obj A.obj ⟶ V⟦(1 : ℤ)⟧)
    (u' : DK.obj W ⟶ ι.functor.obj B.obj)
    (v' : ι.functor.obj B.obj ⟶ W⟦(1 : ℤ)⟧)
    (hT : Triangle.mk s u v ∈ distTriang K)
    (hS : Triangle.mk t u' v' ∈ distTriang K)
    (hA : ((neighborFunctor hJ hK ι).mapForm A).pairing.hom ≫
        (neighborDuality DK hK).map u = v ≫ ((DK.eta V).hom)⟦(1 : ℤ)⟧')
    (hB : ((neighborFunctor hJ hK ι).mapForm B).pairing.hom ≫
        (neighborDuality DK hK).map u' = v' ≫ ((DK.eta W).hom)⟦(1 : ℤ)⟧') :
    ∃ (u'' : DK.obj (V ⊞ W) ⟶ ι.functor.obj (Form.orthSum A B).obj)
      (v'' : ι.functor.obj (Form.orthSum A B).obj ⟶ (V ⊞ W)⟦(1 : ℤ)⟧),
      Triangle.mk (blockPairing s t) u'' v'' ∈ distTriang K ∧
      ((neighborFunctor hJ hK ι).mapForm (Form.orthSum A B)).pairing.hom ≫
        (neighborDuality DK hK).map u'' = v'' ≫ ((DK.eta (V ⊞ W)).hom)⟦(1 : ℤ)⟧' := by
  let F := neighborFunctor hJ hK ι
  letI := F.additive
  let C := Form.orthSum (F.mapForm A) (F.mapForm B)
  let E := F.mapForm (Form.orthSum A B)
  let e : C.Isometry E := Form.Isometry.symm (mapOrthSumIsometry F.toDualityFunctor A B)
  have hC : C.pairing.hom ≫ (neighborDuality DK hK).map (sumConeSecond DK u u') =
      sumConeConnecting v v' ≫ ((DK.eta (V ⊞ W)).hom)⟦(1 : ℤ)⟧' :=
    sumCone_pairing_square_of DK hK u v u' v' _ _ hA hB
  obtain ⟨hT', hC'⟩ := positiveCone_transport DK hK (blockPairing s t) C E e
    (sumConeSecond DK u u') (sumConeConnecting v v')
    (sumCone_distinguished DK s t u v u' v' hT hS) hC
  exact ⟨sumConeSecond DK u u' ≫ e.iso.hom, e.iso.inv ≫ sumConeConnecting v v', hT', hC'⟩

/-- The negative of an actual subcategory cone form represents the negative
symmetric morphism through the actual neighboring inclusion. -/
theorem positiveCone_negative_lift (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) {V : K}
    (s : V ⟶ DK.obj V) (A : (neighborDuality DJ hJ).Form)
    (u : DK.obj V ⟶ ι.functor.obj A.obj)
    (v : ι.functor.obj A.obj ⟶ V⟦(1 : ℤ)⟧)
    (hT : Triangle.mk s u v ∈ distTriang K)
    (hA : ((neighborFunctor hJ hK ι).mapForm A).pairing.hom ≫
        (neighborDuality DK hK).map u = v ≫ ((DK.eta V).hom)⟦(1 : ℤ)⟧') :
    ∃ (u' : DK.obj V ⟶ ι.functor.obj (Form.neg A).obj)
      (v' : ι.functor.obj (Form.neg A).obj ⟶ V⟦(1 : ℤ)⟧),
      Triangle.mk (-s) u' v' ∈ distTriang K ∧
      ((neighborFunctor hJ hK ι).mapForm (Form.neg A)).pairing.hom ≫
        (neighborDuality DK hK).map u' = v' ≫ ((DK.eta V).hom)⟦(1 : ℤ)⟧' := by
  let F := neighborFunctor hJ hK ι
  letI := F.additive
  let C := Form.neg (F.mapForm A)
  let E := F.mapForm (Form.neg A)
  let e : C.Isometry E := Form.Isometry.symm (mapNegIsometry F.toDualityFunctor A)
  obtain ⟨hTneg, hNeg⟩ := positiveCone_negative DK hK s (F.mapForm A) u v hT hA
  change C.pairing.hom ≫ (neighborDuality DK hK).map u =
    (-v) ≫ ((DK.eta V).hom)⟦(1 : ℤ)⟧' at hNeg
  obtain ⟨hT', hC'⟩ := positiveCone_transport DK hK (-s) C E e u (-v) hTneg hNeg
  exact ⟨u ≫ e.iso.hom, e.iso.inv ≫ (-v), hT', hC'⟩

end Submission.Obl.hs304_localization_cone_pullback
