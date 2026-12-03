-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.RegionSheafShift

/-!
# All finite character shifts on the labelled region

Multiplying the sheet label by any residue gives the corresponding unit
character shift. In particular every two finite character kernel sheaves
are isomorphic on the labelled region.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304CoefficientSheaf

noncomputable def scaledRegionSheetMultiplier {K W Y : Type*} [AddGroup K]
    [TopologicalSpace W] [AddAction K (OnePoint W)]
    (q : OnePoint W → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    {m : ℕ} [NeZero m] (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta))
    (s : ZMod m) : LocallyConstant (chartRegionAction q V hq) Circle :=
  LocallyConstant.map (fun b : ZMod m => ZMod.toCircle (s * b))
    (liftedRegionSheetLabel q V hinfty hq beta hbeta)

theorem scaledRegionSheetMultiplier_vadd {K W Y : Type*} [AddGroup K]
    [TopologicalSpace W] [AddAction K W] [AddAction K (OnePoint W)]
    (q : OnePoint W → Y) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    (hsome : ∀ (a : K) (w : W), a +ᵥ OnePoint.some w = OnePoint.some (a +ᵥ w))
    {m : ℕ} [NeZero m] (rho : K →+ ZMod m) (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta))
    (heq : ∀ (a : K) (w : W), q (OnePoint.some w) ∈ V →
      beta (a +ᵥ w) = beta w + rho a) (s : ZMod m) (a : K)
    (x : chartRegionAction q V hq) :
    scaledRegionSheetMultiplier q V hinfty hq beta hbeta s (a +ᵥ x) =
      ZMod.toCircle (s * rho a) * scaledRegionSheetMultiplier q V hinfty hq beta hbeta s x := by
  change ZMod.toCircle (s * liftedRegionSheetLabel q V hinfty hq beta hbeta (a +ᵥ x)) =
    ZMod.toCircle (s * rho a) * ZMod.toCircle (s * liftedRegionSheetLabel q V hinfty hq beta hbeta x)
  rw [liftedRegionSheetLabel_vadd q V hinfty hq hsome rho beta hbeta heq, mul_add,
    AddChar.map_add_eq_mul]
  exact mul_comm _ _

/-- Every residue shift, for every complex character, is an actual
isomorphism of real kernel sheaves over the labelled region. -/
noncomputable def regionCharacterSheafScaledShiftIso {K : Type*} {W Y : Type}
    [AddGroup K] [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace Y]
    [AddAction K W] [AddAction K (OnePoint W)] [ContinuousVAdd K (OnePoint W)]
    (q : C(OnePoint W, Y)) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    (hsome : ∀ (a : K) (w : W), a +ᵥ OnePoint.some w = OnePoint.some (a +ᵥ w))
    {m : ℕ} [NeZero m] (rho : K →+ ZMod m) (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta))
    (heq : ∀ (a : K) (w : W), q (OnePoint.some w) ∈ V →
      beta (a +ᵥ w) = beta w + rho a) (s : ZMod m) (a : K) (zeta : ℂ) :
    characterEigenSheaf (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
        (chartRegionProjection_translation q V hq a) zeta ≅
      characterEigenSheaf (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
        (chartRegionProjection_translation q V hq a) ((ZMod.toCircle (s * rho a) : ℂ) * zeta) :=
  circleMultiplier_eigenSheafIso (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
    (chartRegionProjection_translation q V hq a)
    (scaledRegionSheetMultiplier q V hinfty hq beta hbeta s) (ZMod.toCircle (s * rho a))
    (scaledRegionSheetMultiplier_vadd q V hinfty hq hsome rho beta hbeta heq s a) zeta

/-- For a translate that increments the sheet label by one, all finite
character kernel sheaves on this region are isomorphic. -/
noncomputable def regionFiniteCharacterSheafIso {K : Type*} {W Y : Type}
    [AddGroup K] [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace Y]
    [AddAction K W] [AddAction K (OnePoint W)] [ContinuousVAdd K (OnePoint W)]
    (q : C(OnePoint W, Y)) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    (hsome : ∀ (a : K) (w : W), a +ᵥ OnePoint.some w = OnePoint.some (a +ᵥ w))
    {m : ℕ} [NeZero m] (rho : K →+ ZMod m) (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta))
    (heq : ∀ (a : K) (w : W), q (OnePoint.some w) ∈ V →
      beta (a +ᵥ w) = beta w + rho a) (a : K) (ha : rho a = 1) (i l : ZMod m) :
    characterEigenSheaf (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
        (chartRegionProjection_translation q V hq a) (ZMod.toCircle i : ℂ) ≅
      characterEigenSheaf (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
        (chartRegionProjection_translation q V hq a) (ZMod.toCircle l : ℂ) := by
  have hz : (ZMod.toCircle ((l - i) * rho a) : ℂ) * (ZMod.toCircle i : ℂ) =
      (ZMod.toCircle l : ℂ) := by
    rw [ha, mul_one, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  exact regionCharacterSheafScaledShiftIso q V hinfty hq hsome rho beta hbeta heq
      (l - i) a (ZMod.toCircle i : ℂ) ≪≫
    eqToIso (congrArg (fun z : ℂ =>
      characterEigenSheaf (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
        (chartRegionProjection_translation q V hq a) z) hz)

end Submission.Lib.HS304TestTopology
