import Submission.Obl.hs304_localization_cone_pullback.CongruenceMatrix
import Submission.Obl.hs304_localization_cone_pullback.ConeCoordinates
import Submission.Obl.hs304_localization_cone_pullback.UnimodularCone
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_localization_cone_pullback

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TranslatedDuality
open Submission.Lib.HS304LocalizationBoundary
open Submission.Obl.hs304_shift_dense_double_relation_reflection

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

/-- Discriminant-cone lagrangians imply the exact denominator-congruence
invariant. The only support input is identification of killed objects with
objects of the fully faithful kernel category. -/
theorem conePullbackInvariant_of_unimodularConeLagrangians
    (hJ : DJ.IsExact) (hK : DK.IsExact)
    (ι : ExactDualityFunctor DJ DK) (π : ExactDualityFunctor DK DQ)
    [ι.functor.Full] [ι.functor.Faithful]
    (hker : π.functor.kernel ≤ ι.functor.essImage)
    (hCore : UnimodularConeLagrangians DK hK) :
    ConePullbackInvariant hJ hK ι π := by
  intro V W r s C C' hr hs hC hC'
  obtain ⟨u, v, hsym, hT, hSq⟩ := hC
  obtain ⟨u', v', hsym', hT', hSq'⟩ := hC'
  obtain ⟨un, vn, hTn, hSqn⟩ :=
    positiveCone_negative_lift hJ hK ι (r ≫ s ≫ DK.map r) C' u' v' hT' hSq'
  obtain ⟨us, vs, hTs, hSqs⟩ :=
    positiveCone_sum_lift hJ hK ι s (-(r ≫ s ≫ DK.map r)) C (Form.neg C')
      u v un vn hT hTn hSq hSqn
  let F := neighborFunctor hJ hK ι
  let A := Form.orthSum C (Form.neg C')
  let B := F.toDualityFunctor.mapForm A
  obtain ⟨hTm, hSqm⟩ := positiveCone_congruence DK hK (shearIso r)
    (blockPairing s (-(r ≫ s ≫ DK.map r))) B us vs hTs hSqs
  rw [shear_blockPairing] at hTm
  rw [← hyperbolicFactor_pairing DK s r hsym] at hTm
  obtain ⟨L, a, b, hL⟩ := hCore (V ⊞ W) (Form.hyperbolic DK V)
    (hyperbolicFactor DK s r) B (DK.map (shearIso r).inv ≫ us)
    (vs ≫ (shearIso r).inv⟦(1 : ℤ)⟧') hTm hSqm
  letI := π.commShift
  letI := π.additive
  have hf : IsIso (π.functor.map (hyperbolicFactor DK s r)) :=
    map_hyperbolicFactor_isIso π.functor DK s r hr hs
  have hzero : π.functor.kernel L.obj :=
    (π.functor.mapTriangle.obj (Triangle.mk (hyperbolicFactor DK s r) a b)).isZero₃_of_isIso₁
      (π.distinguished _ hL) hf
  obtain ⟨Z, ⟨e⟩⟩ := hker L.obj hzero
  letI : F.functor.Full := inferInstanceAs ι.functor.Full
  letI : F.functor.Faithful := inferInstanceAs ι.functor.Faithful
  have hA : wittClass (neighborDuality DJ hJ) A = 0 :=
    wittClass_eq_zero_of_lagrangian (reflectLagrangian F L Z e)
  change wittClass (neighborDuality DJ hJ) (Form.orthSum C (Form.neg C')) = 0 at hA
  rw [wittClass_orthSum, wittClass_neg] at hA
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hA)

end Submission.Obl.hs304_localization_cone_pullback
