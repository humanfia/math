import Submission.Obl.hs304_local_point_normalization.SupportCalc.Orthants
import Submission.Obl.hs304_local_point_normalization.SupportedSectionHomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_point_normalization
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
noncomputable section

abbrev coordinateVanishingOpen (N : ℕ) : Opens (Fin N → ℝ) :=
  SupportCalc.coordOpens
    (SupportCalc.positiveHalf (K := TopCat.of (Fin N → ℝ)) (Homeomorph.refl (Fin N → ℝ)))
    (SupportCalc.negativeHalf (K := TopCat.of (Fin N → ℝ)) (Homeomorph.refl (Fin N → ℝ))) N

theorem coordinateVanishingOpen_eq (N : ℕ) :
    coordinateVanishingOpen N = SupportedHom.puncturedOpen (TopCat.of (Fin N → ℝ)) 0 := by
  apply SetLike.coe_injective
  simpa [coordinateVanishingOpen, SupportedHom.puncturedOpen] using
    SupportCalc.coordOpens_top (K := TopCat.of (Fin N → ℝ)) (Homeomorph.refl (Fin N → ℝ))

theorem coordinateVanishesOn_iff {N : ℕ}
    (I : CochainComplex (RealSheaf (TopCat.of (Fin N → ℝ))) ℤ)
    {q : ℤ} (s : (I.X q).obj.obj (op ⊤)) :
    SupportCalc.VanishesOn I (coordinateVanishingOpen N) s ↔
      s ∈ SupportedHom.supportedSectionModule (TopCat.of (Fin N → ℝ)) 0 (I.X q) := by
  change SupportCalc.VanishesOn I (coordinateVanishingOpen N) s ↔
    (I.X q).obj.map (homOfLE (le_top :
      SupportedHom.puncturedOpen (TopCat.of (Fin N → ℝ)) 0 ≤ ⊤)).op s = 0
  constructor
  · intro hs
    exact hs.res_eq_zero le_top (le_of_eq (coordinateVanishingOpen_eq N).symm)
  · intro hs
    have h : (⊤ : Opens (Fin N → ℝ)) ⊓ coordinateVanishingOpen N ≤
        SupportedHom.puncturedOpen (TopCat.of (Fin N → ℝ)) 0 :=
      inf_le_right.trans (le_of_eq (coordinateVanishingOpen_eq N))
    have hh := congrArg ((I.X q).obj.map (homOfLE h).op) hs
    rw [SupportCalc.res_res, map_zero] at hh
    exact hh


def coordinateSupportedCocycleEquiv {N : ℕ}
    (I : CochainComplex (RealSheaf (TopCat.of (Fin N → ℝ))) ℤ) (q : ℤ) :
    SupportCalc.supportedCocycles I (coordinateVanishingOpen N) ⊤ q ≃ₗ[ℝ]
      SupportedHom.pointSupportedCocycles (TopCat.of (Fin N → ℝ)) 0 I q where
  toFun s := ⟨s.val, (coordinateVanishesOn_iff I s.val).mp s.property.1, s.property.2⟩
  invFun s := ⟨s.val, (coordinateVanishesOn_iff I s.val).mpr s.property.1, s.property.2⟩
  left_inv s := rfl
  right_inv s := rfl
  map_add' s t := rfl
  map_smul' c s := rfl


end
end Submission.Obl.hs304_local_point_normalization
