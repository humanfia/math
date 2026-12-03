-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.SheafMultiplier
import Submission.Lib.HS304TestTopology.RegionMultiplier
import Submission.Lib.HS304TestTopology.OpenRestriction

/-!
# Actual character sheaf shifts on the finite-sheet region

The label hypotheses used by the frozen theorem give an actual isomorphism
of real character kernel sheaves on the region avoiding infinity. No label
extension across the boundary, faithfulness, or dimension bound is required.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304CoefficientSheaf

/-- The restricted orbit projection on the invariant labelled region. -/
def chartRegionProjection {K : Type*} {W Y : Type} [AddGroup K]
    [TopologicalSpace W] [TopologicalSpace Y] [AddAction K (OnePoint W)]
    (q : C(OnePoint W, Y)) (V : Set Y)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x) :
    TopCat.of (chartRegionAction q V hq) ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨q x.1, x.2⟩, by fun_prop⟩

/-- Every group element acts continuously on the invariant labelled region. -/
def chartRegionTranslation {K : Type*} {W Y : Type} [AddGroup K]
    [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace Y]
    [AddAction K (OnePoint W)] [ContinuousVAdd K (OnePoint W)]
    (q : C(OnePoint W, Y)) (V : Set Y)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x) (a : K) :
    C(chartRegionAction q V hq, chartRegionAction q V hq) :=
  ⟨fun x => ⟨a +ᵥ x.1, by change q (a +ᵥ x.1) ∈ V; rw [hq]; exact x.2⟩, by fun_prop⟩

theorem chartRegionProjection_translation {K : Type*} {W Y : Type} [AddGroup K]
    [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace Y]
    [AddAction K (OnePoint W)] [ContinuousVAdd K (OnePoint W)]
    (q : C(OnePoint W, Y)) (V : Set Y)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    (a : K) (x : chartRegionAction q V hq) :
    chartRegionProjection q V hq (chartRegionTranslation q V hq a x) =
      chartRegionProjection q V hq x :=
  Subtype.ext (hq a x.1)

/-- Finite sheet labels give actual isomorphisms of the real character
kernel sheaves, shifted by the corresponding unit root. -/
noncomputable def regionCharacterSheafShiftIso {K : Type*} {W Y : Type} [AddGroup K]
    [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace Y]
    [AddAction K W] [AddAction K (OnePoint W)] [ContinuousVAdd K (OnePoint W)]
    (q : C(OnePoint W, Y)) (V : Set Y) (hinfty : q OnePoint.infty ∉ V)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    (hsome : ∀ (a : K) (w : W), a +ᵥ OnePoint.some w = OnePoint.some (a +ᵥ w))
    {m : ℕ} [NeZero m] (rho : K →+ ZMod m) (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ V}.domRestrict beta))
    (heq : ∀ (a : K) (w : W), q (OnePoint.some w) ∈ V →
      beta (a +ᵥ w) = beta w + rho a) (a : K) (zeta : ℂ) :
    characterEigenSheaf (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
        (chartRegionProjection_translation q V hq a) zeta ≅
      characterEigenSheaf (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
        (chartRegionProjection_translation q V hq a) ((ZMod.toCircle (rho a) : ℂ) * zeta) :=
  circleMultiplier_eigenSheafIso (chartRegionProjection q V hq) (chartRegionTranslation q V hq a)
    (chartRegionProjection_translation q V hq a)
    (regionSheetMultiplier q V hinfty hq beta hbeta) (ZMod.toCircle (rho a))
    (regionSheetMultiplier_vadd q V hinfty hq hsome rho beta hbeta heq a) zeta

/-- The ambient translation used by the original character sheaf. -/
def chartTranslation {K W : Type*} [AddGroup K]
    [TopologicalSpace K] [TopologicalSpace W]
    [AddAction K (OnePoint W)] [ContinuousVAdd K (OnePoint W)] (a : K) :
    C(OnePoint W, OnePoint W) := ⟨fun x => a +ᵥ x, by fun_prop⟩

/-- The finite-chart label identifies restrictions of the original
character kernel sheaves. Thus the comparison is tied to the actual
ambient sheaves, without extending the label across the region boundary. -/
noncomputable def chartCharacterRestrictionShiftIso {K : Type*} {W Y : Type}
    [AddGroup K] [TopologicalSpace K] [TopologicalSpace W] [TopologicalSpace Y]
    [AddAction K W] [AddAction K (OnePoint W)] [ContinuousVAdd K (OnePoint W)]
    (q : C(OnePoint W, Y)) (U : Opens Y) (hinfty : q OnePoint.infty ∉ U)
    (hq : ∀ (a : K) (x : OnePoint W), q (a +ᵥ x) = q x)
    (hsome : ∀ (a : K) (w : W), a +ᵥ OnePoint.some w = OnePoint.some (a +ᵥ w))
    {m : ℕ} [NeZero m] (rho : K →+ ZMod m) (beta : W → ZMod m)
    (hbeta : IsLocallyConstant ({w : W | q (OnePoint.some w) ∈ U}.domRestrict beta))
    (heq : ∀ (a : K) (w : W), q (OnePoint.some w) ∈ U →
      beta (a +ᵥ w) = beta w + rho a) (a : K) (zeta : ℂ) :
    (coefficientRestriction ℝ U).obj
        (characterEigenSheaf (TopCat.ofHom q) (chartTranslation a) (hq a) zeta) ≅
      (coefficientRestriction ℝ U).obj
        (characterEigenSheaf (TopCat.ofHom q) (chartTranslation a) (hq a)
          ((ZMod.toCircle (rho a) : ℂ) * zeta)) :=
  characterEigenSheafRestrictionIso (TopCat.ofHom q) U (chartTranslation a) (hq a) zeta ≪≫
    regionCharacterSheafShiftIso q U hinfty hq hsome rho beta hbeta heq a zeta ≪≫
    (characterEigenSheafRestrictionIso (TopCat.ofHom q) U (chartTranslation a) (hq a)
      ((ZMod.toCircle (rho a) : ℂ) * zeta)).symm

end Submission.Lib.HS304TestTopology
