import Submission.Obl.hs304_local_ball_dual_interior_constant.ConcentratedSections
import Submission.Obl.hs304_verdier_sphere_line.ConstantComplexEndomorphisms
import Submission.Obl.hs304_verdier_sphere_line.ConstantNonzero

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance constantLineDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance constantLineSheafLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance constantLineAmbientLinear (X : TopCat.{0}) : Linear ℝ (Ambient X) := ambientLinear X
local instance constantLineShiftLinear (X : TopCat.{0}) (q : ℤ) : (shiftFunctor (Ambient X) q).Linear ℝ := by
  haveI : (shiftFunctor (Ambient X) q ⋙ DerivedCategory.Plus.ι).Linear ℝ :=
    Functor.linear_of_iso ℝ (DerivedCategory.Plus.ι.commShiftIso q).symm
  constructor
  intro A B f r
  apply DerivedCategory.Plus.ι.map_injective
  rw [DerivedCategory.Plus.ι.map_smul]
  exact (shiftFunctor (Ambient X) q ⋙ DerivedCategory.Plus.ι).map_smul r f

/-- Endomorphisms of an actual constant complex on a connected space have
one real scalar coordinate. -/
def constantComplexEndLinearEquiv (X : TopCat.{0}) [ConnectedSpace X] :
    (realConstantComplex X ⟶ realConstantComplex X) ≃ₗ[ℝ] ℝ := by
  let a : ℝ →ₗ[ℝ] (realConstantComplex X ⟶ realConstantComplex X) :=
    LinearMap.toSpanSingleton ℝ _ (𝟙 _)
  have ha : Function.Bijective a := by
    constructor
    · exact smul_left_injective ℝ
        (Submission.Obl.hs304_verdier_sphere_line.realConstantComplex_id_ne_zero X
          (Classical.arbitrary X))
    · intro f
      obtain ⟨r, hr⟩ :=
        Submission.Obl.hs304_verdier_sphere_line.realConstantComplex_endo_eq_smul X f
      exact ⟨r, hr.symm⟩
  exact (LinearEquiv.ofBijective a ha).symm

/-- Simultaneously shifting both constant complexes leaves this Hom line unchanged. -/
def shiftedConstantEndLinearEquiv (X : TopCat.{0}) [ConnectedSpace X] (q : ℤ) :
    ((realConstantComplex X)⟦q⟧ ⟶ (realConstantComplex X)⟦q⟧) ≃ₗ[ℝ] ℝ :=
  (fullyFaithfulHomLinearEquiv (shiftFunctor (Ambient X) q)
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (Ambient X) q)) _ _).symm
    |>.trans (constantComplexEndLinearEquiv X)

end
end Submission.Obl.hs304_local_ball_dual_interior_constant
